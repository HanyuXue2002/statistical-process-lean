import Braiding.PrismIntegral
import Braiding.TimeChart

/-!
# Stokes' formula and conservation for the actual staircase integral

Evaluate an arbitrary abelian group valued cocycle along the classifying
simplices of the affine field. The temporal factor comes first, so the
spatial coboundary of the interval integral is the final endpoint minus
the initial endpoint. Closed translations leave each endpoint unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory Opposite Simplicial
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain GeneralSphereT.StandardModels
open GeneralSphereT.Transport.Prism (Chains gen boundary boundary_gen faces_ofFn
  EM classifyingValue_closed_shift affineField layerOf segment spatialVertices
  vertices vertices_gen boundary_segment)
open Braiding.Time.View (incidence asFun)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable (X : AbstractSimplicialComplex V) (n p : ℕ)

omit [Fintype V] in
theorem spatial_order (x : (orderedComplexSSet X).nonDegenerate p) :
    spatialVertices X p (nonDegenerateSimplexEquiv X p x) =
      List.ofFn (fun i : Fin (p+1) => x.val.val i) := by
  change List.ofFn (fun i : Fin (p+1) =>
    ((nonDegenerateSimplexEquiv X p).symm (nonDegenerateSimplexEquiv X p x)).val.val i) = _
  rw [Equiv.symm_apply_apply]

/-- The table incidence on an ordered simplex is evaluation on its list boundary. -/
theorem incidence_boundary (χ : Chains V →ₗ[ℤ] Q) (σ : Simplex X (p+1)) :
    incidence X Q p (fun τ => χ (gen (spatialVertices X p τ))) σ =
      χ (boundary (gen (spatialVertices X (p+1) σ))) := by
  obtain ⟨x, rfl⟩ := (nonDegenerateSimplexEquiv X (p+1)).surjective σ
  change coboundary X p ((asFun X Q p).symm (fun τ => χ (gen (spatialVertices X p τ))))
    (nonDegenerateSimplexEquiv X (p+1) x) = _
  rw [coboundary_nonDegenerateSimplexEquiv, spatial_order, boundary_gen, faces_ofFn, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change ((-1 : ℤ)^i.val) • χ (gen (spatialVertices X p
    (nonDegenerateSimplexEquiv X p (orderedNonDegenerateFace X x i)))) = _
  simp only [spatial_order, orderedNonDegenerateFace_apply]

variable (ν : EM G (n+1) (p+1) → Q)

def endpoint (a : Cochain X n G) (σ : Simplex X (p+1)) : Q :=
  pullCochain (affineField X n) ν
    (vertices (layerOf X n a) (gen (spatialVertices X (p+1) σ)))

theorem endpoint_closed_shift (a z : Cochain X n G) (hz : coboundary X n z = 0)
    (σ : Simplex X (p+1)) : endpoint X n p ν (a+z) σ = endpoint X n p ν a σ := by
  rw [endpoint, endpoint, vertices_gen, vertices_gen]
  simp only [spatialVertices, List.map_ofFn, pullCochain, gen,
    evaluate_single, one_zsmul, homogeneous_ofFn]
  exact congrArg ν (classifyingValue_closed_shift X n (fun _ => a)
    ((nonDegenerateSimplexEquiv X (p+1)).symm σ).val z hz)

/-- The actual integral has the oriented endpoint difference as coboundary. -/
theorem stokes (hν : ClosedOnEM ν) (a b : Cochain X n G) (σ : Simplex X (p+1)) :
    incidence X Q p (integral X n p ν a b) σ =
      endpoint X n p ν b σ - endpoint X n p ν a σ := by
  let χ := pullCochain (affineField X n) ν
  let L := segment (layerOf X n a) (layerOf X n b)
  let c := gen (spatialVertices X (p+1) σ)
  have e : χ (boundary (segment (layerOf X n a) (layerOf X n b) c)) = 0 :=
    LinearMap.congr_fun (pullCochain_closed (affineField X n) ν hν) (L c)
  rw [boundary_segment, map_sub, map_sub] at e
  exact (incidence_boundary X p (χ.comp L) σ).trans (sub_eq_zero.mp e).symm

/-- A difference of integrals with initial endpoints separated by a
closed shift gives a conserved flow at every spatial simplex. -/
theorem conserved
    (hν : ∀ x : (K (AddCommGrpCat.of G) (n+1)).obj (op ⦋p+2⦌),
      ∑ i : Fin (p+3), ((-1:ℤ)^i.val) • ν ((K (AddCommGrpCat.of G) (n+1)).δ i x) = 0)
    (v z : Cochain X n G) (hz : coboundary X n z = 0) :
    incidence X Q p (integral X n p ν (-(v+z)) 0 - integral X n p ν (-v) 0) = 0 := by
  have hz' : coboundary X n (-z) = 0 := by rw [map_neg, hz, neg_zero]
  rw [map_sub]
  funext σ
  rw [Pi.sub_apply, stokes X n p ν hν, stokes X n p ν hν,
    show -(v+z) = -v + -z by abel, endpoint_closed_shift X n p ν (-v) (-z) hz', sub_self]
  rfl

#print axioms stokes
#print axioms conserved

end Braiding.Interval
