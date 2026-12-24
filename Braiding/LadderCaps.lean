import Braiding.Ladder
import Braiding.JoinBasic
import Braiding.TimeCut
import Braiding.TimeAug

/-! The empty spatial face reads exactly a simplicial q-cocycle. -/
noncomputable section
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain
variable {V : Type} [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G]

def caps (n : ℕ) : (view X G n).Caps where
  cap k I := mask X G n k I
  full := mask_full X G n
  inter := mask_inter X G n
  same := mask_eq X G n
  zero k I := (mask_eq X G n k I _ _).mpr rfl
  add k I _ _ _ _ h h' := by
    apply (mask_eq X G n k I _ _).mpr
    rw [map_add,map_add,(mask_eq X G n k I _ _).mp h,(mask_eq X G n k I _ _).mp h']
  neg k I _ _ h := by
    apply (mask_eq X G n k I _ _).mpr
    rw [map_neg,map_neg,(mask_eq X G n k I _ _).mp h]
  deriv k I a b := deriv X G n k I a b

def top : ∀ n, Top (model X G n) G (n+1)
  | 0 => ⟨AddEquiv.refl G,fun _ => rfl⟩
  | n+1 => ⟨(top n).iso,(top n).vanishes⟩

theorem top_seen : ∀ n a b, see X G n (n+1) ∅ a b ↔ a = b
  | 0,_,_ => Iff.rfl
  | n+1,a,b => top_seen n a b

theorem off_top : ∀ n k, k ≠ n+1 → ∀ a b, see X G n k ∅ a b
  | n,0,_,_,_ => by
    intro τ h
    obtain ⟨i,hi⟩ := (X.isRelLowerSet_faces τ.property.1).1
    exact (Finset.notMem_empty i (h hi)).elim
  | 0,1,h,_,_ => (h rfl).elim
  | 0,k+2,_,a,b => @Subsingleton.elim Unit inferInstance a b
  | n+1,k+1,h,a,b => off_top n k (fun e => h (congrArg Nat.succ e)) a b

/-- The sign belongs to the input q-field, before applying a possibly
nonlinear cochain. It comes from moving past successive time vertices. -/
def joinCoordinate (q : ℕ) : G ≃+ G where
  toFun a := Join.orient q • a
  invFun a := Join.orient q • a
  left_inv a := by dsimp only; rw [← mul_zsmul, Join.orient_sq, one_zsmul]
  right_inv a := by dsimp only; rw [← mul_zsmul, Join.orient_sq, one_zsmul]
  map_add' _ _ := zsmul_add _ _ _

def joinTop (n : ℕ) : Top (model X G n) G (n+1) :=
  ⟨(top X G n).iso.trans (joinCoordinate G (n+1)), (top X G n).vanishes⟩

theorem commonWith (n : ℕ) (T : Top (model X G n) G (n+1)) :
    Common (view X G n) T where
  empty s x y := by
    constructor
    · intro h
      apply EM.based_ext
      intro e
      exact congrArg T.iso ((top_seen X G n _ _).mp (h (n+1) e.val))
    · intro he k e
      by_cases hk : k = n+1
      · subst k
        apply (top_seen X G n _ _).mpr
        exact T.iso.injective (congrArg (fun z => z.z e) he)
      · exact off_top X G n k hk _ _

theorem common (n : ℕ) : Common (view X G n) (joinTop X G n) :=
  commonWith X G n _

theorem rawCommon (n : ℕ) : Common (view X G n) (top X G n) :=
  commonWith X G n _

def invisible (n r : ℕ) (σ : Simplex X r) : AddSubgroup (Cochain X n G) :=
  (show Cochain X n G →+ Cochain X n G from mask X G n 0 σ.val).ker

theorem invisible_iff (n r : ℕ) (σ : Simplex X r) (a b : Cochain X n G) :
    (view X G n).sees 0 σ.val a b ↔ a-b ∈ invisible X G n r σ := by
  change see X G n 0 σ.val a b ↔ mask X G n 0 σ.val (a-b) = 0
  have eq {A : Type} [AddCommGroup A] (f : A →+ A) (x y : A) :
      f x = f y ↔ f (x-y) = 0 := by rw [map_sub, sub_eq_zero]
  exact (mask_eq X G n 0 σ.val a b).trans (eq (mask X G n 0 σ.val) a b)

theorem invisible_on_faces (n r : ℕ) (σ : Simplex X r) (a b : Cochain X n G) :
    a-b ∈ invisible X G n r σ ↔
      ∀ τ : Simplex X n, τ.val ⊆ σ.val → a τ = b τ :=
  (invisible_iff X G n r σ a b).symm

end Braiding.Time.Ladder
