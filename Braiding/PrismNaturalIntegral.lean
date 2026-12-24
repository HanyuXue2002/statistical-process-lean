import Braiding.PrismNaturalCohomology
import Braiding.PrismNaturalFlow
import Braiding.PrismTip

/-! Naturality at the level of individual simplices and staircase chains.
No passage to the quotient or choice of primitive is used for this step. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Interval.Natural
open GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport.Prism (Chains gen vertices vertices_gen affineField
  classifyingValue layerOf segment extend_gen vertices_segment spatialVertices)
open Braiding.Time.DK (Cycles)
variable {V G G' Q Q' : Type} [LinearOrder V] [Fintype V]
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup Q] [AddCommGroup Q']
variable (X : AbstractSimplicialComplex V) (n p : ℕ) (φ : G' →+ G) (ψ : Q →+ Q')

def mapLayer (x : Cochain X n G' × V) : Cochain X n G × V :=
  (coeff X n φ x.1,x.2)

theorem affine_map (w : Fin (n+1) → Cochain X n G' × V) :
    φ (affineField X n w) = affineField X n (fun i => mapLayer X n φ (w i)) := by
  classical
  simp only [affineField,mapLayer]
  split
  · rfl
  · exact map_zero φ

/-- The classifying simplex itself changes by the map on K. -/
theorem mapK_classifying (x : Fin (p+1) → Cochain X n G' × V) :
    mapK (n+1) p φ (classifyingValue (affineField X n) x) =
      classifyingValue (affineField X n) (fun i => mapLayer X n φ (x i)) := by
  apply (Time.EM.toK G (n+1) p).symm.injective
  rw [mapK, Equiv.symm_apply_apply]
  apply Time.EM.based_ext
  intro e
  change φ (((Time.EM.toK G' (n+1) p).symm
    (classifyingValue (affineField X n) x)).z e.val) = _
  rw [classifying_coordinate, classifying_coordinate]
  unfold faceDelta
  rw [Time.map_alt]
  exact congrArg Time.alt (funext fun i =>
    affine_map X n φ (fun j => x (e.val (i.succAbove j))))

/-- Naturality of the pullback cochain on arbitrary list chains. -/
theorem pullCochain_map (f : Cycles G Q (n+1) p) (c : Chains (Cochain X n G' × V)) :
    pullCochain (affineField X n) (mapCycle (n+1) p φ ψ f).val c =
      ψ (pullCochain (affineField X n) f.val (vertices (mapLayer X n φ) c)) := by
  have eq : pullCochain (affineField X n) (mapCycle (n+1) p φ ψ f).val =
      ψ.toIntLinearMap.comp ((pullCochain (affineField X n) f.val).comp
        (vertices (mapLayer X n φ))) := by
    apply Finsupp.lhom_ext'
    intro xs
    apply LinearMap.ext_ring
    change pullCochain (affineField X n) (mapCycle (n+1) p φ ψ f).val (gen xs) =
      ψ (pullCochain (affineField X n) f.val (vertices (mapLayer X n φ) (gen xs)))
    rw [vertices_gen]
    simp only [pullCochain, gen, evaluate_single, one_zsmul]
    by_cases h : xs.length = p+2
    · let u : Fin (p+2) → Cochain X n G' × V := fun i => xs.get (i.cast h.symm)
      have he : List.ofFn u = xs := by
        apply List.ext_getElem
        · simp [h]
        · intro i hi hi'
          rw [List.getElem_ofFn]
          rfl
      rw [← he, List.map_ofFn, homogeneous_ofFn, homogeneous_ofFn, mapCycle_apply,
        mapK_classifying]
      rfl
    · simp [homogeneous,h]
  exact DFunLike.congr_fun eq c

/-- Equality for one signed integral before taking differences. -/
theorem integral_map (f : Cycles G Q (n+1) p) (a b : Cochain X n G') (σ : Simplex X p) :
    integral X n p (mapCycle (n+1) p φ ψ f).val a b σ =
      ψ (integral X n p f.val (coeff X n φ a) (coeff X n φ b) σ) := by
  unfold integral
  rw [pullCochain_map]
  unfold GeneralSphereT.Transport.Prism.segment
  rw [extend_gen, extend_gen, vertices_segment]
  rfl

end Braiding.Interval.Natural
