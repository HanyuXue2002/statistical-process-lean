import Formalization.Transport.TriangulatedSphere
import Mathlib.Order.Hom.WithTopBot

/-! The literal cone on an ordered simplicial inclusion, and its action
on the relative simplicial chain complex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory Opposite Simplicial AlgebraicTopology HomologicalComplex OpenDisk
namespace Braiding.RegionOrientation
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism GeneralSphereT.Transport.RelativeChains

variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable (F : OrderedSimplicialMap X Y)

local instance extLE {U : Type} [LinearOrder U] : LE (Option U) := @WithBot.instLE U inferInstance
local instance extLT {U : Type} [LinearOrder U] : LT (Option U) := @WithBot.instLT U inferInstance
local instance extOrd {U : Type} [LinearOrder U] : LinearOrder (Option U) :=
  @WithBot.linearOrder U inferInstance

omit [Fintype V] [Fintype W] in
theorem base_map (s : Finset (Option V)) :
    coneBaseVertices (s.map F.toOrderEmbedding.withBotMap.toEmbedding) =
      (coneBaseVertices s).map F.toOrderEmbedding.toEmbedding := by
  ext y
  rw [mem_coneBaseVertices,Finset.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    cases x with
    | bot => change (none : Option W) = some y at he; cases he
    | coe x =>
      exact ⟨x,(mem_coneBaseVertices _ _).mpr hx,Option.some.inj he⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨some x,(mem_coneBaseVertices _ _).mp hx,rfl⟩

def cone : OrderedSimplicialMap (simplicialCone X) (simplicialCone Y) where
  toOrderEmbedding := F.toOrderEmbedding.withBotMap
  map_mem := by
    intro s hs
    refine ⟨hs.1.map,?_⟩
    rw [base_map]
    rcases hs.2 with e|m
    · exact Or.inl (by rw [e,Finset.map_empty])
    · exact Or.inr (F.map_mem m)

omit [Fintype V] [Fintype W] in
theorem bottom :
    literalConeBottomMap X ≫ (cone F).toSSetMap =
      F.toSSetMap ≫ literalConeBottomMap Y := by
  rfl

omit [Fintype V] [Fintype W] in
theorem respects : ∀ Δ (x : (orderedComplexSSet (simplicialCone X)).obj Δ),
    x ∈ (literalConeBottomSubcomplex X).obj Δ →
      (cone F).toSSetMap.app Δ x ∈ (literalConeBottomSubcomplex Y).obj Δ := by
  rintro Δ _ ⟨x,rfl⟩
  exact ⟨F.toSSetMap.app Δ x,rfl⟩

def coneMap : coneRelative X ⟶ coneRelative Y :=
  altChains.map (relMap _ _ (cone F).toSSetMap (respects F))

end Braiding.RegionOrientation

#print axioms Braiding.RegionOrientation.coneMap
