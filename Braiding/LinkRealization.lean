import Braiding.LinkGeometry
import Formalization.Transport.TriangulatedSphere

/-! The link of the empty face is included. For dimension zero mere
nonemptiness suffices: no choice of orientation on a pair of points is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Link
open AlgebraicTopology OpenDisk GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism

variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {d : ℕ}

def Triangulated (X : AbstractSimplicialComplex V) (d : ℕ) : Prop :=
  Nonempty (SSet.toTop.obj (orderedComplexSSet X) ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) ∧
  PureInDimension X d ∧ ∃ c : Simplex X d → ℤ,
    boundary (orientedFacets X d c) = 0 ∧ ∀ σ, c σ = 1 ∨ c σ = -1

def SphereLinks (X : AbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ I : Finset V, (I = ∅ ∨ I ∈ X) → I.card ≤ d →
    Nonempty (Vertex X I) ∧ (I.card < d → Triangulated (link X I) (d - I.card))

theorem SphereLinks.reduced (h : SphereLinks X d) : ReducedLinks X Q d := by
  intro I hi hk
  obtain ⟨⟨b⟩,ht⟩ := h I hi hk
  refine ⟨b,fun j hj => ?_⟩
  obtain ⟨⟨e⟩,hp,c,hc,unit⟩ := ht (by omega)
  have hs := fundamentalClass_of_triangulation _ _ e b (by omega) hp c hc unit
  exact reducedExact_of_orientation _ _ c hc hs b j hj

end Braiding.Link
