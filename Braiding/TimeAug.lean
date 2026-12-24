import Braiding.TimeSpace
import Braiding.TimeEM
import Formalization.SimplicialDegreeZero

/-! At spatial degree zero, equality on two distinct vertices forces a
locally constant table to depend only on the common K(G,q) variable. -/
noncomputable section
namespace Braiding.Time
open GeneralSphereT.SimplicialCochain Descent
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {C : Complex} {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {q : ℕ}

def Constants (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q] :=
  ∀ f : Cochain X 0 Q, coboundary X 0 f = 0 → ∃ a, constantCochain X a = f

def vrt (X : AbstractSimplicialComplex V) (a : V) : Simplex X 0 :=
  ⟨{a},X.singleton_mem _,by simp⟩

structure Common (R : View C V) (T : Top C G q) : Prop where
  empty : ∀ s (x y : Label C s), R.Same ∅ x y ↔ T.get x = T.get y

namespace Common
variable {R : View C V} {T : Top C G q} (H : Common R T)
variable (X Q)

def pull (s : ℕ) : (EM G q s → Q) →+ R.E X Q 0 s where
  toFun f := ⟨fun x => constantCochain X (f (T.get x)),fun _ x y h =>
    congrArg f ((H.empty _ _ _).mp (h.mono (Finset.empty_subset _)))⟩
  map_zero' := by ext; rfl
  map_add' := by intros; ext; rfl

variable {X Q}

include H in
theorem descends {s : ℕ} (K : R.Cut s) (hc : Constants X Q)
    {a b : V} (hab : a ≠ b) (f : R.E X Q 0 s) (hf : (R.tables X Q).h 0 s f = 0)
    (x y : Label C s) (h : T.get x = T.get y) : f.val x = f.val y := by
  have eq (t : Label C s) (σ : Simplex X 0) : f.val (K.keep σ.val t) = f.val t := by
    have same := f.property σ _ _ (K.invisible (Finset.Subset.refl σ.val) t)
    obtain ⟨c,hc'⟩ := hc (f.val t) (congrFun (congrArg Subtype.val hf) t)
    obtain ⟨d,hd'⟩ := hc (f.val (K.keep σ.val t)) (congrFun (congrArg Subtype.val hf) _)
    rw [← hc',← hd'] at same ⊢
    exact congrArg (constantCochain X) same
  have red (t : Label C s) : f.val (K.keep ∅ t) = f.val t := by
    have inter : (vrt X a).val ∩ (vrt X b).val = ∅ := by
      ext i
      simp [vrt]
      grind
    rw [← inter,← K.inter,eq,eq]
  exact (red x).symm.trans ((congrArg f.val ((K.same _ _ _).mp
    ((H.empty _ x y).mpr h))).trans (red y))

def augmentation (K : ∀ s, R.Cut s) (hc : Constants X Q)
    {a b : V} (hab : a ≠ b) : Augmentation (R.tables X Q) (EM.base G Q q) where
  pull := H.pull X Q
  inj s := by
    intro f g h
    funext z
    obtain ⟨x,rfl⟩ := T.onto s z
    exact congrArg (fun t : R.E X Q 0 s => t.val x (vrt X a)) h
  closed s f := Subtype.ext (funext fun x => coboundary_constantCochain X (f (T.get x)))
  exact0 s f hf := by
    let u (z : EM G q s) := (T.onto s z).choose
    refine ⟨fun z => f.val (u z) (vrt X a),?_⟩
    apply Subtype.ext
    funext x
    change constantCochain X (f.val (u (T.get x)) (vrt X a)) = f.val x
    rw [H.descends (K s) hc hab f hf _ x (T.onto s (T.get x)).choose_spec]
    obtain ⟨c,hc'⟩ := hc (f.val x) (congrFun (congrArg Subtype.val hf) x)
    rw [← hc']
    rfl
  commute s f := by
    apply Subtype.ext
    funext x
    apply Finsupp.ext
    intro τ
    change alt (fun i => constantCochain X (f (T.get (x.face i)))) τ =
      alt (fun i => f ((T.get x).face i))
    simp only [alt,Finsupp.finsetSum_apply,Finsupp.smul_apply,constantCochain_apply,T.get_face]

end Common
end Braiding.Time
