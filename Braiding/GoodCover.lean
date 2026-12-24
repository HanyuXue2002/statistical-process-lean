import Braiding.CoverEnlargement
import Braiding.CoverLift
import Braiding.GeneralRegionOrientationCycle
import Braiding.ReadDual
import Braiding.Additive

/-! Theorem 5.5 for an arbitrary finite good cover by subcomplexes.

Vertex completion detects the given prism class. Face completion is used
separately for a split injection of regional tables. The composite between
the two all-face groups is injective, hence bijective by duality with
finitely generated integral processes. No inducedness condition is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance goodSimplex (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _
local instance goodFaces (K : AbstractSimplicialComplex V) : Fintype (NonemptySimplex K) :=
  Fintype.ofFinite _
attribute [local instance] faceOrder
local instance goodFlags : Fintype (NonemptySimplex D.faceCompletion) := Fintype.ofFinite _

variable (d n : ℕ) (b : V) (hp : PureInDimension X d) (hq : n < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)

omit [Fintype I] in
theorem weights_eq :
    D.weights d coeff = RegionOrientation.weight D.vertexMap d coeff := by
  funext τ
  by_cases h : τ.val ∈ X
  · let σ : Simplex X d := ⟨τ.val,h,τ.property.2⟩
    have e : D.vertexMap.mapSimplex σ = τ := by
      apply Subtype.ext
      change σ.val.map (Function.Embedding.refl _) = τ.val
      rw [Finset.map_refl]
    refine Eq.trans (D.weights_inside d coeff σ) ?_
    rw [← e,RegionOrientation.weight_inside]
  · rw [D.weights_outside d coeff τ h,RegionOrientation.weight_outside]
    rintro ⟨σ,rfl⟩
    apply h
    change σ.val.map (Function.Embedding.refl _) ∈ X
    rw [Finset.map_refl]
    exact σ.property.1

include hs in
theorem completion_sphere (hg : D.Good) :
    IsRelativeHomologySphere D.completion d (D.weights d coeff) (D.cycle d coeff hz) := by
  have ht := RegionOrientation.sphere D.vertexMap d coeff hz hs (D.vertex_quasi hg)
  have he := D.weights_eq d coeff
  generalize D.cycle d coeff hz = hz'
  revert hz'
  rw [he]
  exact fun _ => ht

theorem injective_of_good (hg : D.Good) :
    Function.Injective (D.regionU (G:=G) d n b hp hq coeff hz hs) :=
  D.injective d n b hp hq coeff hz hs (D.completion_sphere d coeff hz hs hg)

variable [Finite G]

theorem bijective_of_good (hg : D.Good) :
    Function.Bijective (D.regionU (G:=G) d n b hp hq coeff hz hs) := by
  let p := AllFaces.prismEquiv (G:=G) X n d b hq coeff hz hs
  let r := D.toFaceCompletion (G:=G) n b
  let f := D.throughRegions n r
  have hr : Function.Injective r.onClasses := D.faceCompletion_injective n b hg
  have eq (a) : f.onClasses (p a) =
      r.onClasses (D.regionU d n b hp hq coeff hz hs a) := by
    rw [show f = D.throughRegions n r from rfl,throughRegions_apply]
    exact congrArg r.onClasses (D.fromFaces_prism d n b hp hq coeff hz hs a)
  have hi : Function.Injective f.onClasses := by
    intro x y
    obtain ⟨a,rfl⟩ := p.surjective x
    obtain ⟨a',rfl⟩ := p.surjective y
    rw [eq,eq]
    exact fun e => congrArg p (D.injective_of_good d n b hp hq coeff hz hs hg (hr e))
  have ht := RegionOrientation.sphere D.flagMap d coeff hz hs (D.flag_quasi hg)
  have hsur := (f.onClasses_bijective_of_injective b (singleVertex X b) d hq
    coeff hz hs _ _ ht hi).surjective
  refine ⟨D.injective_of_good d n b hp hq coeff hz hs hg,fun m => ?_⟩
  obtain ⟨x,hx⟩ := hsur (r.onClasses m)
  obtain ⟨a,rfl⟩ := p.surjective x
  exact ⟨a,hr ((eq a).symm.trans hx)⟩

include b hp hq hs in
theorem test_of_good (hg : D.Good) : D.Test G d n :=
  (D.criterion d n b hp hq coeff hz hs).mp
    ((convention _).bijective.comp (D.bijective_of_good d n b hp hq coeff hz hs hg))

/-! The final statements require only the original triangulated sphere, its
orientation, and the good-cover hypothesis. No completion data occur here. -/
variable (realize : SSet.toTop.obj (orderedComplexSSet X) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
  (signs : ∀ σ, coeff σ = 1 ∨ coeff σ = -1)

local instance goodGroup : AddCommGroup (Classes (reverse (D.data (G:=G) n))) :=
  (multiplierClassification _).addCommGroup

/-- The additive isomorphism in Theorem 5.5, in the gauge convention.
The physical degree is n+1. -/
def goodClassification (hg : D.Good) :
    NormalizedEMCohomology G (n+1) d ≃+ Classes (reverse (D.data (G:=G) n)) :=
  let h := fundamentalClass_of_triangulation X d realize b (by omega) hp coeff hz signs
  D.classification d n b hp hq coeff hz h (D.test_of_good d n b hp hq coeff hz h hg)

/-- The image of each representative is the specified triangle integral. -/
theorem goodClassification_mk (hg : D.Good) (ω : NormalizedCocycle G (n+1) d) :
    ∃ m : Multiplier (reverse (D.data (G:=G) n)),
      D.goodClassification d n b hp hq coeff hz realize signs hg (Quotient.mk _ ω) =
        Quotient.mk _ m ∧
      ∀ t s a, m.value (t,s,a) = -physicalPrism X n d ω.val coeff (-t) (-s) a :=
  D.regionT_representative d n b hp hq coeff hz
    (fundamentalClass_of_triangulation X d realize b (by omega) hp coeff hz signs) ω

include b hp hq hz realize signs in
/-- A single regional basis change achieves the standard form, and the
class of the cocycle is unique. -/
theorem good_unique_standard (hg : D.Good) (m : Multiplier (reverse (D.data (G:=G) n))) :
    ∃! x : NormalizedEMCohomology G (n+1) d,
      ∃ ω : NormalizedCocycle G (n+1) d, Quotient.mk _ ω = x ∧
        Equivalent (reverse (D.data (G:=G) n)) m.value
          (fun u => -physicalPrism X n d ω.val coeff (-u.1) (-u.2.1) u.2.2) := by
  have h := fundamentalClass_of_triangulation X d realize b (by omega) hp coeff hz signs
  exact D.unique_standard d n b hp hq coeff hz h
    (D.test_of_good d n b hp hq coeff hz h hg) m

end Braiding.Cover
