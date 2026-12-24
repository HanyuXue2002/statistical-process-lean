import Braiding.Source
import Formalization.Transport

/-! Direct interface with the previously checked classification. The parameter
n in Lean is the degree of the moves, so the paper's q is n+1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Vacuum
open AlgebraicTopology OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism

variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable (X : AbstractSimplicialComplex V) (d n : ℕ)
local instance (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _

/-- Theorem 2.7 on the original cochain orbit, before imposing ZZ. -/
theorem scalar (c : Source.LocalProduct (topFacetData (G:=G) X d n))
    (w : Word (Cochain X n G)) (hw : Source.Statistical c w) :
    ∃ p, ∀ a, Source.run c.value a w = (0,p) :=
  Source.initial_state_independent (coboundaryToRange_surjective X n) c w hw

variable (realize : SSet.toTop.obj (orderedComplexSSet X) ≃ₜ
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
variable (b : V) (hq : n < d) (hp : PureInDimension X d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (signs : ∀ σ, coeff σ = 1 ∨ coeff σ = -1)

def label : TopMultiplierClasses (G:=G) X d n ≃+ NormalizedEMCohomology G (n+1) d :=
  (triangulatedSphereTriangleIso X d realize b n hq hp coeff hz signs).symm

theorem label_eq (m m' : SimplicialMultiplier (G:=G) X d n) :
    label X d n realize b hq hp coeff hz signs (Quotient.mk _ m) =
      label X d n realize b hq hp coeff hz signs (Quotient.mk _ m') ↔
      Equivalent (topFacetData X d n) m.value m'.value := by
  rw [(label X d n realize b hq hp coeff hz signs).injective.eq_iff,← classCharacter_eq_iff]
  exact ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

/-- The same simultaneous change of basis, now tested against the actual
cohomology class from the geometric sphere, with no auxiliary character. -/
theorem strict_iff (m : SimplicialMultiplier (G:=G) X d n) :
    Equivalent (topFacetData X d n) m.value (fun _ => 0) ↔
      label X d n realize b hq hp coeff hz signs (Quotient.mk _ m) = 0 := by
  let L := topFacetData (G:=G) X d n
  let e := label (G:=G) X d n realize b hq hp coeff hz signs
  have hz' : (Quotient.mk _ (zeroMultiplier L) : TopMultiplierClasses (G:=G) X d n) = 0 := by
    apply (multiplierClassification L).injective
    exact (classCharacter_zero L).trans ((multiplierClassification L).apply_symm_apply 0).symm
  have he := label_eq X d n realize b hq hp coeff hz signs m (zeroMultiplier L)
  rw [hz',map_zero] at he
  exact he.symm

theorem finite_detection [Finite G] :
    ∃ W : Finset (Word (Cochain X n G)),
      (∀ w ∈ W, Statistical (L:=topFacetData (G:=G) X d n) w) ∧
      (∀ w ∈ W, ∀ (m : SimplicialMultiplier (G:=G) X d n) a,
        (w.foldl (hop m a) (0,0)).2 = (w.foldl (hop m 0) (0,0)).2) ∧
      ∀ (m m' : SimplicialMultiplier (G:=G) X d n) a,
        label X d n realize b hq hp coeff hz signs (Quotient.mk _ m) =
        label X d n realize b hq hp coeff hz signs (Quotient.mk _ m') ↔
        ∀ w ∈ W, (w.foldl (hop m a) (0,0)).2 = (w.foldl (hop m' a) (0,0)).2 := by
  obtain ⟨W,hW,h,h'⟩ := finite_statistics_on_vacuum_orbit (G:=G) X d n
  exact ⟨W,hW,h,fun m m' a =>
    (label_eq X d n realize b hq hp coeff hz signs m m').trans (h' m m' a)⟩

end Braiding.Vacuum
