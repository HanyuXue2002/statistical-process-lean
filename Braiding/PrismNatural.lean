import Braiding.PrismNaturalIntegral
import Braiding.PrismNaturalDK
import Braiding.PrismIdentification

/-! Naturality of the sphere classification, simultaneously contravariant
in G and covariant in Q. The comparison is already an equality for each
representative of the class and every spatial simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Braiding.Interval.Natural
open GeneralSphereT.SimplicialCochain Braiding.Time.Ladder Braiding.Link
open Braiding.Time.DK (Cycles label normalized_representative)
variable {V G G' Q Q' : Type} [LinearOrder V] [Fintype V]
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup Q] [AddCommGroup Q']
variable {X : AbstractSimplicialComplex V} {n d r : ℕ}
  (hG : ReducedLinks X G d) (hG' : ReducedLinks X G' d) (hn : n < d)
  (φ : G' →+ G) (ψ : Q →+ Q')

theorem cycleFlow_map (f : Cycles G Q (n+1) (r+1)) :
    flowCycles hG hG' hn r φ ψ (cycleFlow hG hn Q (r+1) f) =
      cycleFlow hG' hn Q' (r+1) (mapCycle (n+1) (r+1) φ ψ f) := by
  apply Subtype.ext
  funext v z σ
  rw [flowCycles_apply, cycleFlow_apply, cycleFlow_apply, integral_map, integral_map,
    map_neg, map_zero, map_sub]
  rfl

/-- Commutativity holds already for the cylinder homomorphism, when
only G and G' satisfy the link conditions. -/
theorem cylinder_natural (u : Time.EM.Cohomology G Q (n+1) (r+1)) :
    flowMap hG hG' hn r φ ψ (cylinder hG hn Q r u) =
      cylinder hG' hn Q' r (cohomologyMap (n+1) (r+1) φ ψ u) := by
  obtain ⟨f,_,rfl⟩ := normalized_representative G Q (n+1) (r+1) u
  rw [cylinder_mk, flowMap_mk, cycleFlow_map, cohomologyMap_label, cylinder_mk]

/-- Naturality of the classification isomorphism, including the
trivial-coefficient endpoint at spatial degree d. -/
theorem sphereIntegralIso_natural (h : SphereLinks X d)
    (hr : r+1 < d ∨ Subsingleton Q) (hr' : r+1 < d ∨ Subsingleton Q')
    (u : Time.EM.Cohomology G Q (n+1) (r+1)) :
    flowMap h.reduced h.reduced hn r φ ψ (sphereIntegralIso G Q h hn hr u) =
      sphereIntegralIso G' Q' h hn hr' (cohomologyMap (n+1) (r+1) φ ψ u) :=
  cylinder_natural h.reduced h.reduced hn φ ψ u

/-- The inverse recovers a cohomology class naturally from the flow. -/
theorem sphereIntegralIso_symm_natural (h : SphereLinks X d)
    (hr : r+1 < d ∨ Subsingleton Q) (hr' : r+1 < d ∨ Subsingleton Q')
    (j : Classes Q (h.reduced (Q:=G)) hn r) :
    cohomologyMap (n+1) (r+1) φ ψ ((sphereIntegralIso G Q h hn hr).symm j) =
      (sphereIntegralIso G' Q' h hn hr').symm (flowMap h.reduced h.reduced hn r φ ψ j) := by
  apply (sphereIntegralIso G' Q' h hn hr').injective
  rw [← sphereIntegralIso_natural hn φ ψ h hr hr', AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

#print axioms sphereIntegralIso_natural
#print axioms sphereIntegralIso_symm_natural

end Braiding.Interval.Natural
