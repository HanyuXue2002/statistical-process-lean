import Braiding.PrismFlow

/-!
# Cone comparison on chains

Cone the constant layer or the interval with a vertex labelled by the zero
primitive. Applying the cocycle to the cone boundary expresses the
interval integral as a difference of cones and a spatial coboundary.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport.Prism (EM gen spatialVertices affineField layerOf segment
  cons vertices boundary boundary_cons boundary_segment)
open Braiding.Time.View (incidence)

variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable (X : AbstractSimplicialComplex V) (n r : ℕ) (ν : EM G (n+1) (r+2) → Q)

/-- The single-vertex cone on the layer with primitive −v. -/
def apex (c : V) (v : Cochain X n G) (σ : Simplex X (r+1)) : Q :=
  pullCochain (affineField X n) ν (cons (0,c)
    (vertices (layerOf X n (-v)) (gen (spatialVertices X (r+1) σ))))

/-- The cone on the integral from −v to 0. -/
def coneIntegral (c : V) (v : Cochain X n G) (σ : Simplex X r) : Q :=
  pullCochain (affineField X n) ν (cons (0,c)
    (segment (layerOf X n (-v)) (layerOf X n 0) (gen (spatialVertices X r σ))))

theorem apex_stokes (hν : ClosedOnEM ν) (c : V) (v : Cochain X n G) :
    integral X n (r+1) ν (-v) 0 + apex X n r ν c v =
      apex X n r ν c 0 - incidence X Q r (coneIntegral X n r ν c v) := by
  funext σ
  let χ := pullCochain (affineField X n) ν
  let S := segment (layerOf X n (-v)) (layerOf X n 0)
  let o : Cochain X n G × V := (0,c)
  let z := gen (spatialVertices X (r+1) σ)
  have hv : χ (boundary (cons o (segment (layerOf X n (-v)) (layerOf X n 0) z))) = 0 :=
    LinearMap.congr_fun (pullCochain_closed (affineField X n) ν hν) (cons o (S z))
  rw [boundary_cons, boundary_segment] at hv
  simp only [map_sub] at hv
  have h : incidence X Q r (coneIntegral X n r ν c v) σ = χ (cons o (S (boundary z))) :=
    incidence_boundary X r ((χ.comp (cons o)).comp S) σ
  rw [Pi.add_apply, Pi.sub_apply, h, apex, apex, neg_zero]
  change χ (S z) + χ (cons o (vertices (layerOf X n (-v)) z)) =
    χ (cons o (vertices (layerOf X n 0) z)) - χ (cons o (S (boundary z)))
  have hS : χ (S z) = χ (cons o (vertices (layerOf X n 0) z)) -
      χ (cons o (vertices (layerOf X n (-v)) z)) - χ (cons o (S (boundary z))) :=
    sub_eq_zero.mp hv
  rw [hS]
  abel

#print axioms apex_stokes

end Braiding.Interval
