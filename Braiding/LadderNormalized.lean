import Braiding.LadderExplicit
import Braiding.TimeKClass

/-! Classification in terms of normalized cocycles on the Dold–Kan model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n r d : ℕ}
variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d) (hn : n < d) (hp : r+1 < d)

/-- Equality to the cone representative up to one normalized local decoration. -/
def Represents (f : DK.Cycles G Q (n+1) (r+1)) (j : (chart Q hG hn).flows (r+1)) : Prop :=
  ∃ l : Cochain X n G → Simplex X r → Q, Reads (invisible X G n r) l ∧ l 0 = 0 ∧
    ∀ v z, j.val v z - (standardFlow hG hQ hn hp (DK.convertCycle G Q (n+1) (r+1) f)).val v z =
      View.incidence X Q r (l v - l (v+z.val))

theorem represents_iff (f : DK.Cycles G Q (n+1) (r+1)) (j : (chart Q hG hn).flows (r+1)) :
    Represents hG hQ hn hp f j ↔ (j : Classes Q hG hn r) =
      classification hG hQ hn hp (DK.label G Q (n+1) (r+1) f) := by
  let g := DK.convertCycle G Q (n+1) (r+1) f
  let k := standardFlow hG hQ hn hp g
  let mk := QuotientAddGroup.mk' ((chart Q hG hn).decorations r)
  change _ ↔ mk j = classification hG hQ hn hp (g : EM.Cohomology G Q (n+1) (r+1))
  rw [classification_mk]
  change _ ↔ mk j = mk k
  rw [← sub_eq_zero, ← map_sub]
  exact ((decorations hG hn r (j-k)).symm).trans (QuotientAddGroup.eq_zero_iff _).symm

/-- A normalized representative exists and the ambiguity is exactly an
ordinary coboundary on K. The decorating family need not be unique. -/
theorem normalized_classification (j : (chart Q hG hn).flows (r+1)) :
    ∃ f : DK.Cycles G Q (n+1) (r+1), DK.Normalized G Q (n+1) (r+1) f.val ∧
      Represents hG hQ hn hp f j ∧
      ∀ g : DK.Cycles G Q (n+1) (r+1), Represents hG hQ hn hp g j ↔
        ∃ b, DK.diff (DK.space G (n+1)) Q (r+1) b = f.val - g.val := by
  let e := classification hG hQ hn hp
  obtain ⟨f, hf, he⟩ := DK.normalized_representative G Q (n+1) (r+1)
    (e.symm (j : Classes Q hG hn r))
  have hj : (j : Classes Q hG hn r) = e (DK.label G Q (n+1) (r+1) f) := by
    rw [he, e.apply_symm_apply]
  refine ⟨f,hf,(represents_iff hG hQ hn hp f j).mpr hj,fun g => ?_⟩
  rw [represents_iff, hj, ← DK.label_eq_iff]
  exact e.injective.eq_iff

end Braiding.Time.Ladder
