import Braiding.LadderExplicit
import Braiding.LadderSimplex

/-! Testing a representative on one chosen simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}
variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
variable (hn : n < d) (hp : r+1 < d)

variable (σ : Simplex X (r+1))

include hQ hp in
/-- The local comparison may use an arbitrary normalized decoration.
Only its restriction to faces of σ enters the test. -/
theorem class_eq_iff_on (j k : (chart Q hG hn).flows (r+1)) :
    (j : Classes Q hG hn r) = k ↔
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, j.val v z σ - k.val v z σ =
        View.incidence X Q r (l v - l (v+z.val)) σ := by
  let C := chart Q hG hn
  let mk := QuotientAddGroup.mk' (C.decorations r)
  change mk j = mk k ↔ _
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h
    have hmem : j-k ∈ C.decorations r := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨l, hl, hz, he⟩ := (decorations hG hn r (j-k)).mp hmem
    exact ⟨l, hl, hz, fun v z => congrFun (he v z) σ⟩
  · rintro ⟨l, hl, _, he⟩
    obtain ⟨a, rfl⟩ := C.extend r l hl
    let b := C.flowMap (r+1) (Chart.decoratePot _ r a)
    have eq : ∀ v z, (j-k).val v z σ = b.val v z σ := by
      intro v z
      exact (he v z).trans (congrFun (C.decoration_apply r a v z) σ).symm
    have hb : mk b = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨a, rfl⟩
    exact (class_eq_of_simplex hG hQ hn hp σ (j-k) b eq).trans hb

/-- A test for any proposed formula, independent of a choice of mixed
Stokes data. The candidate must already satisfy the three flow laws. -/
theorem one_simplex_test (ν : Cocycles G Q n r) (j : (chart Q hG hn).flows (r+1)) :
    (j : Classes Q hG hn r) =
      classification hG hQ hn hp (ν : EM.Cohomology G Q (n+1) (r+1)) ↔
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, j.val v z σ - (standardFlow hG hQ hn hp ν).val v z σ =
        View.incidence X Q r (l v - l (v+z.val)) σ := by
  rw [classification_mk]
  exact class_eq_iff_on hG hQ hn hp σ j _

theorem label_eq_of_agree (ν μ : Cocycles G Q n r)
    (agree : ∀ v z, (standardFlow hG hQ hn hp ν).val v z σ =
      (standardFlow hG hQ hn hp μ).val v z σ) :
    (ν : EM.Cohomology G Q (n+1) (r+1)) = μ := by
  apply (classification hG hQ hn hp).injective
  rw [classification_mk, classification_mk]
  exact class_eq_of_simplex hG hQ hn hp σ _ _ agree

end Braiding.Time.Ladder
