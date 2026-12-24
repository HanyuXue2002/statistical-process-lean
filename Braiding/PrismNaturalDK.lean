import Braiding.PrismNaturalCohomology
import Braiding.PrismNaturalFlow

/-! The action on simplicial cocycle coordinates is the actual map
obtained by applying Dold–Kan to φ concentrated in degree q. In particular
pulling back a normalized representative preserves normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace Braiding.Interval.Natural
open CategoryTheory Opposite Simplicial
open GeneralSphereT.SimplicialCochain GeneralSphereT.DoldKanExplicitBridge
open GeneralSphereT.StandardModels
open Braiding.Time
variable {V G G' Q Q' : Type} [LinearOrder V] [Fintype V]
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup Q] [AddCommGroup Q']
variable (q p : ℕ) (φ : G' →+ G) (ψ : Q →+ Q')

def sphereMap : sphereComplex (AddCommGrpCat.of G') q ⟶ sphereComplex (AddCommGrpCat.of G) q :=
  (HomologicalComplex.single AddCommGrpCat (ComplexShape.down ℕ) q).map
    (AddCommGrpCat.ofHom φ)

private theorem sphereMap_comp (X : AbstractSimplicialComplex V)
    (a : Cochain X q G') (ha : coboundary X q a = 0)
    (b : Cochain X q G) (hb : coboundary X q b = 0) (he : b = coeff X q φ a) :
    cocycleSphereChainMap X q b hb = cocycleSphereChainMap X q a ha ≫ sphereMap q φ := by
  have key : cochainEquivNormalizedCochainHom X q b =
      cochainEquivNormalizedCochainHom X q a ≫ AddCommGrpCat.ofHom φ := by
    apply (orderedComplexSSet X).normalizedChainComplex_hom_ext
      (R := (integralCoefficients : AddCommGrpCat.{0}))
    intro x hx
    apply integralCoefficients_hom_ext
    simp only [ConcreteCategory.comp_apply]
    rw [cochainEquivNormalizedCochainHom_nonDegenerate_generator X q b ⟨x,hx⟩,
      cochainEquivNormalizedCochainHom_nonDegenerate_generator X q a ⟨x,hx⟩, he]
    rfl
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f, cocycleSphereChainMap_f_self, cocycleSphereChainMap_f_self,
    sphereMap, HomologicalComplex.single_map_f_self, key]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The coefficient map on K as a simplicial morphism. -/
def denormalizedMap : DK.space G' q ⟶ DK.space G q := denormalize.map (sphereMap q φ)

theorem mapK_eq_denormalized (x : (DK.space G' q).obj (op ⦋p⦌)) :
    mapK q p φ x = (denormalizedMap q φ).app (op ⦋p⦌) x := by
  obtain ⟨u,rfl⟩ := (EM.toK G' q p).surjective x
  rw [mapK_toK, EM.toK_apply, EM.toK_apply, standardGlobalKEquiv_apply,
    standardGlobalKEquiv_apply]
  let a := EM.toStandard G' q p u
  let b := EM.toStandard G q p (mapEM q p φ u)
  have he : b.val = coeff (standardSimplex p) q φ a.val := by
    apply Finsupp.ext
    intro σ
    obtain ⟨e,rfl⟩ := (faceEmbeddingEquivSimplex p q).surjective σ
    dsimp only [a,b]
    rw [coeff_apply, EM.toStandard_apply, EM.toStandard_apply]
    rfl
  have h := sphereMap_comp q φ (standardSimplex p) a.val (LinearMap.mem_ker.mp a.property)
    b.val (LinearMap.mem_ker.mp b.property) he
  dsimp only [a,b] at h
  unfold cocycleToKMap
  rw [h, simplicialMapOfNormalizedChainMap_comp]
  rfl

theorem mapK_degeneracy (x : (DK.space G' q).obj (op ⦋p⦌)) (i : Fin (p+1)) :
    mapK q (p+1) φ ((DK.space G' q).σ i x) = (DK.space G q).σ i (mapK q p φ x) := by
  rw [mapK_eq_denormalized, mapK_eq_denormalized]
  exact ConcreteCategory.congr_hom ((denormalizedMap q φ).naturality (SimplexCategory.σ i).op) x

theorem mapCycle_normalized (f : DK.Cycles G Q q p) (hf : DK.Normalized G Q q p f.val) :
    DK.Normalized G' Q' q p (mapCycle q p φ ψ f).val := by
  intro i x
  rw [mapCycle_apply, mapK_degeneracy, hf, map_zero]

end Braiding.Interval.Natural
