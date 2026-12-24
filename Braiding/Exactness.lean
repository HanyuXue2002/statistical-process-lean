import Braiding.DescentFlow
import Mathlib.Algebra.BigOperators.Fin

/-! Two criteria for the descent theorem. The spatial argument separates
variables integrally using commuting idempotents. In the time direction
only a cone inside each orbit is used, with no averaging over G. -/
noncomputable section
namespace Braiding.Descent
universe u
variable {E : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (E r s)]
variable {D : Tables E}

/-- At fixed time degree, P_i resets coordinate i to its base value.
Coordinates absent from a face have no effect there. -/
structure Resets (D : Tables E) (s : ℕ) (I : Type u) where
  P : ∀ r, I → E r s →+ E r s
  commute : ∀ r i j x, P r i (P r j x) = P r j (P r i x)
  reset : ∀ r i x, P r i (P r i x) = P r i x
  space : ∀ r i x, D.h r s (P r i x) = P (r+1) i (D.h r s x)

namespace Resets
variable {s : ℕ} {I : Type u} (R : Resets D s I)

/-- Pure support components. A reset either fixes the whole term or kills it. -/
def Pure (r : ℕ) (x : E r s) := ∀ i, R.P r i x = x ∨ R.P r i x = 0

/-- Only exactness on the individual support components is needed.
For the empty support this is the augmented sphere condition. Other
components are computed on the corresponding links. -/
def OnSupports (p : ℕ) :=
  ∀ r, r < p → ∀ x : E (r+1) s, R.Pure (r+1) x → D.h (r+1) s x = 0 →
    ∃ a, D.h r s a = x

theorem split [Fintype I] {p : ℕ} (h : R.OnSupports p) (r) (hr : r < p)
    (x : E (r+1) s) (hx : D.h (r+1) s x = 0) : ∃ a, D.h r s a = x := by
  classical
  suffices aux : ∀ U : Finset I, ∀ y : E (r+1) s, D.h (r+1) s y = 0 →
      (∀ j, j ∉ U → R.P (r+1) j y = y ∨ R.P (r+1) j y = 0) → ∃ a, D.h r s a = y by
    exact aux Finset.univ x hx (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro y hy e
    exact h r hr y (fun i => e i (by simp)) hy
  | @insert i U _hi ih =>
    intro y hy e
    let P := R.P (r+1)
    have z : D.h (r+1) s (P i y) = 0 := by rw [R.space,hy,map_zero]
    obtain ⟨u,hu⟩ := ih (P i y) z (by
      intro j hj
      by_cases ji : j=i
      · subst j; exact Or.inl (R.reset _ _ _)
      rw [R.commute]
      rcases e j (by simp [ji,hj]) with a|a
      · rw [a]; exact Or.inl rfl
      · rw [a,map_zero]; exact Or.inr rfl)
    obtain ⟨v,hv⟩ := ih (y - P i y) (by rw [map_sub,hy,z,sub_zero]) (by
      intro j hj
      rw [map_sub]
      by_cases ji : j=i
      · subst j; rw [R.reset,sub_self]; exact Or.inr rfl
      rw [R.commute]
      rcases e j (by simp [ji,hj]) with a|a
      · rw [a]; exact Or.inl rfl
      · rw [a,map_zero,sub_zero]; exact Or.inr rfl)
    exact ⟨u+v,by rw [map_add,hu,hv,add_sub_cancel]⟩

end Resets

/-- Coordinates in the time direction. W may include both the face
index and the component. Each cone stays in its own component. -/
structure TimeTable (D : Tables E) (r : ℕ) (Q : Type u) [AddCommGroup Q] where
  W : ℕ → Type u
  read : ∀ s, E r s ≃+ (W s → Q)
  face : ∀ s, Fin (s+2) → W (s+1) → W s
  coboundary : ∀ s x a, read (s+1) (D.v r s x) a =
    ∑ i : Fin (s+2), ((-1:ℤ)^i.val) • read s x (face s i a)
  cone : ∀ s, W s → W (s+1)
  first : ∀ s a, face s 0 (cone s a) = a
  rest : ∀ s (i : Fin (s+2)) a, face (s+1) i.succ (cone (s+1) a) = cone s (face s i a)

namespace TimeTable
variable {r : ℕ} {Q : Type u} [AddCommGroup Q] (T : TimeTable D r Q)

def primitive (s : ℕ) (x : E r (s+1)) :=
  (T.read s).symm (fun a => T.read (s+1) x (T.cone s a))

theorem fills (s : ℕ) (x : E r (s+1)) (closed : D.v r (s+1) x = 0) :
    D.v r s (T.primitive s x) = x := by
  apply (T.read (s+1)).injective
  funext a
  rw [T.coboundary,primitive,AddEquiv.apply_symm_apply]
  have h := T.coboundary (s+1) x (T.cone (s+1) a)
  rw [closed,map_zero,Pi.zero_apply,Fin.sum_univ_succ] at h
  simp only [Fin.val_zero,pow_zero,one_zsmul,T.first,Fin.val_succ,pow_succ,
    mul_neg_one,neg_zsmul,T.rest,Finset.sum_neg_distrib,← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h.symm).symm

end TimeTable

variable {I : ℕ → Type u} [∀ s, Fintype (I s)] {Q : Type u} [AddCommGroup Q]

theorem spatial_exact (R : ∀ s, Resets D s (I s)) {p : ℕ}
    (links : ∀ s, (R s).OnSupports p) : D.SpatialExact p :=
  fun r hr s => (R s).split (links s) r hr

theorem time_exact (T : ∀ r, TimeTable D r Q) : D.TimeExact :=
  fun r s x hx => ⟨(T r).primitive s x,(T r).fills s x hx⟩

def Chart.resolved {V : Type u} [AddCommGroup V] {Z : AddSubgroup V} {S : ℕ → Type u}
    (C : Chart D Z S Q) {K : ℕ → Type u} [∀ s, AddCommGroup (K s)] {B : Base K}
    (A : Augmentation D B) (r : ℕ) (R : ∀ s, Resets D s (I s))
    (links : ∀ s, (R s).OnSupports (r+1)) (T : ∀ j, TimeTable D j Q) :
    B.Cohomology (r+1) ≃+ C.FlowQuotient r :=
  C.classification A r (spatial_exact R links) (time_exact T)

end Braiding.Descent
