import Braiding.LadderClass
import Braiding.TimeLift

/-! Additive cocycle-level representative constructed by iterated cones.
There are no extra Stokes hypotheses for this representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}
variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
variable (hn : n < d) (hp : r+1 < d)

abbrev Cocycles (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (n r : ℕ) :=
  ↥(((EM.base G Q (n+1)).d (r+2)).ker)

def standardPotential :
    Cocycles G Q n r →+ Chart.Pot ((view X G n).tables X Q) (r+1) :=
  (potential X G n Q (r+1)).comp
    (((augment G n hQ (lt_trans (Nat.succ_pos _) hp)).pullCycle (r+1)).comp
      (Chart.orientationEquiv (r+1) (Cocycles G Q n r)).toAddMonoidHom)

def standardFlow :
    Cocycles G Q n r →+ (chart Q hG hn).flows (r+1) :=
  ((chart Q hG hn).flowMap (r+1)).comp (standardPotential hQ hp)

/-- Readout on actual cochains with a closed move z. -/
theorem standardFlow_apply (ν : Cocycles G Q n r)
    (v : Cochain X n G) (z : closed X G n) :
    (standardFlow hG hQ hn hp ν).val v z =
      (view X G n).readZero X Q (r+1) (standardPotential hQ hp ν).val (v+z.val) -
      (view X G n).readZero X Q (r+1) (standardPotential hQ hp ν).val v := rfl

/-- This is the image of the input cohomology class. -/
theorem classification_mk (ν : Cocycles G Q n r) :
    classification hG hQ hn hp (ν : EM.Cohomology G Q (n+1) (r+1)) =
      (standardFlow hG hQ hn hp ν : Classes Q hG hn r) := by
  let B := EM.base G Q (n+1)
  let A := augment G n hQ (lt_trans (Nat.succ_pos _) hp)
  let C := chart Q hG hn
  let μ := Tables.timeSign (r+1) • ν
  let a := A.pullCycle (r+1) μ
  have eq : (μ : B.Cohomology (r+1)) =
      Tables.timeSign (r+1) • (ν : B.Cohomology (r+1)) :=
    map_zsmul (QuotientAddGroup.mk' (B.bd (r+1)).range) _ ν
  change C.classification A r (space G n hQ hp) (timeExact X G n Q)
    (Tables.timeSign (r+1) • (ν : B.Cohomology (r+1))) = _
  rw [← eq]
  exact C.classification_apply A (space G n hQ hp) (timeExact X G n Q) μ
    (potential X G n Q (r+1) a)
    (F_stokes X G n Q (r+1) 0 a.val a.property.1 a.property.2)

/-- Every conserved local table differs from an explicit standard
solution by one normalized local decoration. -/
theorem normal_form (j : (chart Q hG hn).flows (r+1)) :
    ∃ ν : Cocycles G Q n r, ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, j.val v z - (standardFlow hG hQ hn hp ν).val v z =
        View.incidence X Q r (l v - l (v+z.val)) := by
  obtain ⟨x,hx⟩ := (classification hG hQ hn hp).surjective (j : Classes Q hG hn r)
  obtain ⟨ν,rfl⟩ := Quotient.exists_rep x
  rw [classification_mk] at hx
  have hj : j - standardFlow hG hQ hn hp ν ∈ (chart Q hG hn).decorations r := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' _) (j - standardFlow hG hQ hn hp ν) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hx.symm
  exact ⟨ν,(decorations hG hn r _).mp hj⟩

end Braiding.Time.Ladder
