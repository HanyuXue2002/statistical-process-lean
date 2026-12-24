import Braiding.GeneralRegionOrientation
import Braiding.CoverComparison

/-! Transfer an absolute homology equivalence to the chain complex of the
literal cone modulo its base, keeping track of the given inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology HomologicalComplex
namespace Braiding.RegionOrientation
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism GeneralSphereT.Transport.RelativeChains
open GeneralSphereT.Transport.SpatialPair

variable {V W : Type} [LinearOrder V] [LinearOrder W]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable (F : OrderedSimplicialMap X Y)

local instance pairLE {U : Type} [LinearOrder U] : LE (Option U) := @WithBot.instLE U inferInstance
local instance pairLT {U : Type} [LinearOrder U] : LT (Option U) := @WithBot.instLT U inferInstance
local instance pairOrd {U : Type} [LinearOrder U] : LinearOrder (Option U) :=
  @WithBot.linearOrder U inferInstance

private abbrev seq (X : AbstractSimplicialComplex V) :=
  SpatialPair.sequence (simplicialCone X) (literalConeBottomMap X)

def mapPair : seq X ⟶ seq Y where
  τ₁ := SSet.chainComplexMap F.toSSetMap Z
  τ₂ := SSet.chainComplexMap (cone F).toSSetMap Z
  τ₃ := coneMap F
  comm₁₂ := by
    ext n : 1
    apply gen_ext
    intro x
    symm
    change (SSet.chainComplexMap (cone F).toSSetMap Z).f n
      ((SSet.chainComplexMap (literalConeBottomMap X) Z).f n (gen _ x)) =
      (SSet.chainComplexMap (literalConeBottomMap Y) Z).f n
        ((SSet.chainComplexMap F.toSSetMap Z).f n (gen _ x))
    rw [map_gen,map_gen,map_gen,map_gen]
    rfl
  comm₂₃ := by
    ext n : 1
    apply gen_ext
    intro x
    symm
    change (coneMap F).f n (desc _ _ (gen _ x)) =
      desc _ _ ((SSet.chainComplexMap (cone F).toSSetMap Z).f n (gen _ x))
    rw [desc_gen,map_gen,desc_gen]
    exact relMap_symbol _ _ (cone F).toSSetMap (respects F) x

theorem quasi_cone : QuasiIso (SSet.chainComplexMap (cone F).toSSetMap Z) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (SSet.homologyMap (cone F).toSSetMap Z i)
  cases i with
  | zero =>
    have := cone_aug X
    have := cone_aug Y
    let e := (orderedComplexSSet (simplicialCone Y)).homology₀ε Z
    have : IsIso (SSet.homologyMap (cone F).toSSetMap Z 0 ≫ e) := by
      unfold e
      rw [DifferentialGeometry.SSet.homologyMap_homology₀ε]
      infer_instance
    exact IsIso.of_isIso_comp_right _ e
  | succ n => exact (cone_vanish X _ (by omega)).isIso (cone_vanish Y _ (by omega)) _

theorem quasi_relative (h : QuasiIso (SSet.chainComplexMap F.toSSetMap Z)) :
    QuasiIso (coneMap F) :=
  HomologySequence.quasiIso_τ₃ (mapPair F) (sequence_exact _ _) (sequence_exact _ _)
    h (quasi_cone F)

end Braiding.RegionOrientation
