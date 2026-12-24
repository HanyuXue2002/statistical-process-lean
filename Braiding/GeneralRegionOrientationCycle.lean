import Braiding.GeneralRegionOrientation
import Braiding.GeneralRegionOrientationWeight

/-! The actual signed relative cycle is carried to the extension by
zero, prior to passing to homology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory Opposite Simplicial AlgebraicTopology HomologicalComplex OpenDisk
namespace Braiding.RegionOrientation
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism GeneralSphereT.Transport.RelativeChains

variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable (F : OrderedSimplicialMap X Y) (d : ℕ) (coeff : Simplex X d → ℤ)

local instance cycLE {U : Type} [LinearOrder U] : LE (Option U) := @WithBot.instLE U inferInstance
local instance cycLT {U : Type} [LinearOrder U] : LT (Option U) := @WithBot.instLT U inferInstance
local instance cycOrd {U : Type} [LinearOrder U] : LinearOrder (Option U) :=
  @WithBot.linearOrder U inferInstance

local instance coneFin {T : Type} [Fintype T]
    (K : AbstractSimplicialComplex T) (k : ℕ) : Fintype (Simplex K k) := Fintype.ofFinite _

omit [Fintype V] [Fintype W] in
theorem on_vertex (σ : Simplex X d) (i : Fin (d+2)) :
    cone F (coneVertices X d σ i) = coneVertices Y d (F.mapSimplex σ) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact congrArg some (congrFun (sorted F d σ) j)

theorem on_simplex (σ : Simplex X d) :
    (relMap _ _ (cone F).toSSetMap (respects F)).app (op ⦋d+1⦌)
      (relativeString (simplicialCone X) (literalConeBottomSubcomplex X)
        (coneVertices X d σ)) =
      relativeString (simplicialCone Y) (literalConeBottomSubcomplex Y)
        (coneVertices Y d (F.mapSimplex σ)) := by
  have hx : Admissible (simplicialCone X) (coneVertices X d σ) :=
    ⟨(coneVertices_strict X d σ).monotone,coneVertices_mem X d σ⟩
  have hy : Admissible (simplicialCone Y) (coneVertices Y d (F.mapSimplex σ)) :=
    ⟨(coneVertices_strict Y d _).monotone,coneVertices_mem Y d _⟩
  rw [relativeString,dite_eq_left hx,relativeString,dite_eq_left hy,relMap_symbol]
  apply congrArg (symbol (literalConeBottomSubcomplex Y))
  apply Subtype.ext
  exact OrderHom.ext _ _ (funext (on_vertex F d σ))

theorem on_chain :
    (relMap _ _ (cone F).toSSetMap (respects F)).app (op ⦋d+1⦌)
      (alternatingConeCycle X d coeff) =
      alternatingConeCycle Y d (weight F d coeff) := by
  unfold alternatingConeCycle
  rw [orientedCone_sum, orientedCone_sum]
  simp only [map_sum, map_smul, map_zsmul, relativeRead_ofFn]
  rw [sum_weight]
  apply Finset.sum_congr rfl
  intro σ _
  rw [on_simplex]

variable (hz : boundary (orientedFacets X d coeff) = 0)

theorem on_fundamental :
    (coneMap F).f (d+1) (signedFundamental X d coeff hz).val =
      (signedFundamental Y d (weight F d coeff) (cycle F d coeff hz)).val :=
  on_chain F d coeff

theorem on_classifying_map :
    ChainSphere.mapOfCycle _ (d+1) (signedFundamental X d coeff hz) ≫ coneMap F =
      ChainSphere.mapOfCycle _ (d+1)
        (signedFundamental Y d (weight F d coeff) (cycle F d coeff hz)) := by
  apply ChainSphere.evaluation_injective
  rw [ChainSphere.evaluation_mapOfCycle]
  apply Subtype.ext
  have h := congrArg Subtype.val (ChainSphere.evaluation_mapOfCycle _ (d+1)
    (signedFundamental X d coeff hz))
  exact (congrArg ((coneMap F).f (d+1)) h).trans (on_fundamental F d coeff hz)

theorem sphere (hs : IsRelativeHomologySphere X d coeff hz) (hq : QuasiIso (coneMap F)) :
    IsRelativeHomologySphere Y d (weight F d coeff) (cycle F d coeff hz) := by
  unfold IsRelativeHomologySphere at hs ⊢
  rw [← on_classifying_map F d coeff hz]
  infer_instance

end Braiding.RegionOrientation

#print axioms Braiding.RegionOrientation.on_fundamental
#print axioms Braiding.RegionOrientation.sphere
