import Braiding.TimeTable
import Formalization.SimplicialDegreeZero

/-! The actual augmented spatial cochains, read backwards as a chain complex.
The differential has no signs in this basis. The top copy of G is the
spatial augmentation, not an additional label on each vertex. -/
noncomputable section
namespace Braiding.Time
open GeneralSphereT.SimplicialCochain
variable {V : Type} [LinearOrder V] [Fintype V]

namespace Complex
def point (G : Type) [AddCommGroup G] : Complex where
  W k := Nat.casesOn k G (fun _ => Unit)
  group k := by cases k <;> dsimp <;> infer_instance
  d _ := 0
  dd _ _ := rfl

def push (C : Complex) {A : Type} [AddCommGroup A] (f : C.W 0 →+ A)
    (h : ∀ x, f (C.d 0 x) = 0) : Complex where
  W k := Nat.casesOn k A C.W
  group k := by cases k <;> dsimp <;> infer_instance
  d k := by cases k with
    | zero => exact f
    | succ j => exact C.d j
  dd k := by cases k with
    | zero => exact h
    | succ j => exact C.dd j
end Complex

namespace Ladder
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G]

def constants : G →+ Cochain X 0 G where
  toFun := constantCochain X
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

structure Tail (n : ℕ) where
  C : Complex
  map : C.W 0 →+ Cochain X n G
  lower : ∀ x, map (C.d 0 x) = 0
  upper : ∀ x, coboundary X n (map x) = 0

def tail : (n : ℕ) → Tail X G n
  | 0 => ⟨Complex.point G, constants X G, fun _ => map_zero (constants X G),
      fun x => coboundary_constantCochain X x⟩
  | n+1 =>
    let T := tail n
    ⟨T.C.push T.map T.lower,(coboundary X n).toAddMonoidHom,T.upper,
      coboundary_coboundary X n⟩

def model (n : ℕ) : Complex :=
  (tail X G n).C.push (tail X G n).map (tail X G n).lower

def read (n : ℕ) (x : (model X G n).W 0) : Cochain X n G := x

def seeAux : ∀ k n, Finset V → (model X G n).W k → (model X G n).W k → Prop
  | 0, n, I, a, b => ∀ τ : Simplex X n, τ.val ⊆ I → read X G n a τ = read X G n b τ
  | _+1, 0, _, a, b => a = b
  | k+1, n+1, I, a, b => seeAux k n I a b

abbrev see (n k : ℕ) := seeAux X G k n

theorem weaken : ∀ n k {I J : Finset V}, I ⊆ J → ∀ a b, see X G n k J a b → see X G n k I a b
  | _,0,_,_,h,_,_,e => fun τ hτ => e τ (hτ.trans h)
  | 0,_+1,_,_,_,_,_,e => e
  | n+1,k+1,_,_,h,a,b,e => weaken n k h a b e

def view (n : ℕ) : View (model X G n) V where
  sees := see X G n
  mono k _ _ h a b := weaken X G n k h a b

def maskAux : ∀ k n, Finset V → (model X G n).W k →+ (model X G n).W k
  | 0,n,I =>
    (show Cochain X n G →+ Cochain X n G from
      { toFun := fun a => Finsupp.equivFunOnFinite.symm (fun τ => if τ.val ⊆ I then a τ else 0)
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp; split <;> simp })
  | _+1,0,_ => AddMonoidHom.id _
  | k+1,n+1,I => maskAux k n I

abbrev mask (n k : ℕ) := maskAux X G k n

theorem mask_full : ∀ n k u, mask X G n k Finset.univ u = u
  | n,0,u => by
    apply Finsupp.ext
    intro τ
    change (if τ.val ⊆ Finset.univ then read X G n u τ else 0) = _
    exact ite_eq_left (Finset.subset_univ _)
  | 0,_+1,_ => rfl
  | n+1,k+1,u => mask_full n k u

theorem mask_inter : ∀ n k I J u,
    mask X G n k I (mask X G n k J u) = mask X G n k (I ∩ J) u
  | n,0,I,J,u => by
    apply Finsupp.ext
    intro τ
    change (if τ.val ⊆ I then (if τ.val ⊆ J then read X G n u τ else 0) else 0) =
      if τ.val ⊆ I ∩ J then read X G n u τ else 0
    by_cases h : τ.val ⊆ I <;> by_cases e : τ.val ⊆ J <;> simp [h,e,Finset.subset_inter_iff]
  | 0,_+1,_,_,_ => rfl
  | n+1,k+1,I,J,u => mask_inter n k I J u

theorem mask_eq : ∀ n k I u v,
    see X G n k I u v ↔ mask X G n k I u = mask X G n k I v
  | n,0,I,u,v => by
    change (∀ τ : Simplex X n, τ.val ⊆ I → read X G n u τ = read X G n v τ) ↔
      read X G n (mask X G n 0 I u) = read X G n (mask X G n 0 I v)
    rw [Finsupp.ext_iff]
    change _ ↔ ∀ τ : Simplex X n,
      (if τ.val ⊆ I then read X G n u τ else 0) =
      (if τ.val ⊆ I then read X G n v τ else 0)
    exact forall_congr' (fun τ => by by_cases h : τ.val ⊆ I <;> simp [h])
  | 0,_+1,_,_,_ => Iff.rfl
  | n+1,k+1,I,u,v => mask_eq n k I u v

theorem deriv : ∀ n k I a b, see X G n (k+1) I a b →
    see X G n k I ((model X G n).d k a) ((model X G n).d k b)
  | 0,0,_,_,_,h => fun _ _ => h
  | 0,k+1,_,_,_,h => congrArg ((model X G 0).d (k+1)) h
  | n+1,0,I,a,b,h => by
    intro τ hτ
    change coboundary X n (read X G n a) τ = coboundary X n (read X G n b) τ
    simp only [coboundary_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [h (eraseVertex X τ v.val v.property) ((Finset.erase_subset _ _).trans hτ)]
  | n+1,k+1,I,a,b,h => deriv n k I a b h

end Ladder
end Braiding.Time
