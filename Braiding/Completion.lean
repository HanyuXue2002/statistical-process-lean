import Braiding.Transfer
import Braiding.AllFaces
import Braiding.Naturality
import Braiding.SphereRegion

/-! The specified prism on the completion of a cover.
The top cycle is extended by zero. Purity of the completion is unnecessary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism
variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance completionSimplices (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _

local instance completionFaces (Y : AbstractSimplicialComplex V) : Fintype (NonemptySimplex Y) := Fintype.ofFinite _
variable (d n : ℕ) (b : V) (hp : PureInDimension X d) (hq : n < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)


def weights (σ : Simplex D.completion d) : ℤ := by
  classical
  exact if h : σ.val ∈ X then coeff ⟨σ.val,h,σ.property.2⟩ else 0

omit [Fintype I] in
theorem weights_inside (σ : Simplex X d) :
    D.weights d coeff (Naturality.embed D.included σ) = coeff σ := by
  simp [weights,Naturality.embed,σ.property.1]

omit [LinearOrder V] [Fintype V] [Fintype I] in
theorem weights_outside (σ : Simplex D.completion d) (h : σ.val ∉ X) :
    D.weights d coeff σ = 0 := by
  simp [weights,h]

include hz in
theorem cycle : boundary (orientedFacets D.completion d (D.weights d coeff)) = 0 :=
  Naturality.boundary_zero D.included coeff _ (D.weights_inside d coeff)
    (D.weights_outside d coeff) hz

variable (hc : IsRelativeHomologySphere D.completion d (D.weights d coeff) (D.cycle d coeff hz))

theorem compatible (a : NormalizedEMCohomology G (n+1) d) :
    (D.intoCompletion (G:=G) n b).onClasses (D.regionU d n b hp hq coeff hz hs a) =
    AllFaces.prismEquiv D.completion n d b hq (D.weights d coeff) (D.cycle d coeff hz) hc a := by
  induction a using Quotient.inductionOn with | _ ω =>
    rw [AllFaces.prismEquiv_mk]
    let m := physicalPrismMultiplier X n d b
      (reducedExact_of_orientation X d coeff hz hs b n hq)
      ω.val ω.property.1 ω.property.2 coeff hz
    let u := (D.intoCompletion (G:=G) n b).pull ((D.enlarge (G:=G) d n).pull m)
    let v := AllFaces.representative D.completion n d b hq (D.weights d coeff) (D.cycle d coeff hz) hc ω
    have eq : v.value = u.value := by
      funext ⟨t,s,a⟩
      exact Naturality.physicalPrism_eq D.included ω.val coeff (D.weights d coeff)
        (D.weights_inside d coeff) (D.weights_outside d coeff) t s a
        (Extension.move D.included n t) (Extension.move D.included n s)
        (Extension.state D.included n a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    change Quotient.mk _ u = Quotient.mk _ v
    apply Quotient.sound
    apply (classCharacter_eq_iff _ _ _).mpr
    apply (equivalent_iff _ _ _).mpr
    rw [eq]
    exact fun _ _ => rfl

include hc in
/-- Distinct classes cannot become identified by region rephasing.
This direction does not need induced regions or carrier fillings. -/
theorem injective :
    Function.Injective (D.regionU (G:=G) d n b hp hq coeff hz hs) := by
  intro x y h
  apply (AllFaces.prismEquiv D.completion n d b hq (D.weights d coeff)
    (D.cycle d coeff hz) hc).injective
  rw [← D.compatible d n b hp hq coeff hz hs hc,
      ← D.compatible d n b hp hq coeff hz hs hc,h]

include hc in
theorem bijective (hi : D.Induced) (hf : D.Fill) :
    Function.Bijective (D.regionT (G:=G) d n b hp hq coeff hz hs) := by
  apply (convention _).bijective.comp
  refine ⟨D.injective d n b hp hq coeff hz hs hc,fun m => ?_⟩
  obtain ⟨a,ha⟩ := (AllFaces.prismEquiv D.completion n d b hq
    (D.weights d coeff) (D.cycle d coeff hz) hc).surjective
      ((D.intoCompletion (G:=G) n b).onClasses m)
  refine ⟨a,D.completion_injective n b hi hf ?_⟩
  exact (D.compatible d n b hp hq coeff hz hs hc a).trans ha

include b hp hq hs hc in
theorem test_of_completion (hi : D.Induced) (hf : D.Fill) : D.Test G d n :=
  (D.criterion d n b hp hq coeff hz hs).mp (D.bijective d n b hp hq coeff hz hs hc hi hf)

end Braiding.Cover
