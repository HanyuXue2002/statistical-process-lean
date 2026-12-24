import Braiding.Completion
import Braiding.VertexCover
import Braiding.Additive

/-! The q=1 case avoids the induced-subcomplex and filling hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding.Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _
local instance (Y : AbstractSimplicialComplex V) : Fintype (NonemptySimplex Y) := Fintype.ofFinite _
variable (d : ℕ) (b : V) (hp : PureInDimension X d) (hq : 0 < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)
variable (hc : IsRelativeHomologySphere D.completion d (D.weights d coeff) (D.cycle d coeff hz))

include b hp hq hs hc in
theorem test_of_connected (h : D.EdgeConnected) : D.Test G d 0 := by
  apply (D.criterion d 0 b hp hq coeff hz hs).mp
  apply (convention _).bijective.comp
  refine ⟨D.injective d 0 b hp hq coeff hz hs hc,fun m => ?_⟩
  obtain ⟨a,ha⟩ := (AllFaces.prismEquiv D.completion 0 d b hq
    (D.weights d coeff) (D.cycle d coeff hz) hc).surjective
      ((D.intoCompletion (G:=G) 0 b).onClasses m)
  refine ⟨a,D.vertex_completion_injective b h ?_⟩
  exact (D.compatible d 0 b hp hq coeff hz hs hc a).trans ha

end Braiding.Cover
