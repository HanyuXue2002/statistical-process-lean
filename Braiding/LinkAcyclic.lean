import Formalization.Transport.TriangulatedSphere
import Formalization.Transport.SphereCohomologyVanishing

/-! Contractible realizations have no reduced cohomology with any
abelian coefficients. The bottom inclusion into the cone induces
homology isomorphisms, hence its projective relative complex contracts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Braiding.Link
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial AlgebraicTopology OpenDisk
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport GeneralSphereT.Transport.Prism
open GeneralSphereT.Transport.SpatialPair GeneralSphereT.Transport.RelativeChains
open DifferentialGeometry.Homology

private theorem primitive_acyclic {C : ChainComplex (ModuleCat ℤ) ℕ}
    [∀ i, Projective (C.X i)] (h : ∀ i, IsZero (C.homology i))
    {k : ℕ} {U : ModuleCat ℤ} (f : C.X (k+1) ⟶ U) (hf : C.d (k+2) (k+1) ≫ f = 0) :
    ∃ g : C.X k ⟶ U, C.d (k+1) k ≫ g = f := by
  have hz : QuasiIso (0 : C ⟶ C) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (h i).isIso (h i) _
  obtain ⟨e,he⟩ := (ChainComplex.quasiIso_iff_of_projective _).mp hz
  let H := e.homotopyInvHomId.symm
  refine ⟨H.hom k (k+1) ≫ f, ?_⟩
  have hh := H.comm (k+1)
  simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, id_f,
    he, Limits.comp_zero, zero_f, add_zero] at hh
  have eq := congrArg (fun t : C.X (k+1) ⟶ C.X (k+1) => t ≫ f) hh
  simpa only [Category.id_comp, Preadditive.add_comp, Category.assoc, hf, Limits.comp_zero,
    add_zero] using eq.symm

variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable (X : AbstractSimplicialComplex V)
local instance coneLE : LE (Option V) := @WithBot.instLE V inferInstance
local instance coneLT : LT (Option V) := @WithBot.instLT V inferInstance
local instance coneOrder : LinearOrder (Option V) := @WithBot.linearOrder V inferInstance

private abbrev Y := orderedComplexSSet X
private abbrev CY := orderedComplexSSet (simplicialCone X)
private abbrev S := sequence (simplicialCone X) (literalConeBottomMap X)

private instance : (Y X).Finite := by
  let : (Y X).HasDimensionLT (Fintype.card V) := ⟨fun n hn => by
    ext x
    simp only [SSet.mem_degenerate_iff_notMem_nonDegenerate, Set.top_eq_univ, Set.mem_univ, iff_true]
    intro hx
    have h := Fintype.card_le_of_injective x.val
      ((mem_orderedComplexSSet_nonDegenerate_iff_injective X x).mp hx)
    change Fintype.card (Fin (n+1)) ≤ Fintype.card V at h
    rw [Fintype.card_fin] at h
    omega⟩
  exact SSet.finite_of_hasDimensionLT (Y X) (Fintype.card V)
    (fun k _ => Finite.of_equiv (Simplex X k) (nonDegenerateSimplexEquiv X k).symm)

variable [ContractibleSpace (SSet.toTop.obj (orderedComplexSSet X))]

theorem acyclic_positive (n : ℕ) : IsZero ((orderedComplexSSet X).homology Z (n+1)) := by
  let T := SSet.toTop.obj (Y X)
  have he : (Y X).homology Z (n+1) ≅ reducedSingularHomology Z T (n+1) :=
    DifferentialGeometry.SSet.realizationHomologyIso Z (Y X) (n+1) ≪≫
      (reducedSingularHomologySuccIso Z T n).symm
  exact (isZero_reducedSingularHomology_of_contractible Z T (n+1)).of_iso he

theorem acyclic_aug : IsIso ((orderedComplexSSet X).homology₀ε Z) := by
  let u : Y X ⟶ TopCat.toSSet.obj (SSet.toTop.obj (Y X)) := sSetTopAdj.unit.app (Y X)
  let : QuasiIso (DifferentialGeometry.SSet.realizationChainMap (Y X) Z) :=
    DifferentialGeometry.SSet.quasiIso_realizationChainMap_of_finite Z _
  let : IsIso (SSet.homologyMap u Z 0) :=
    (isoOfQuasiIsoAt (DifferentialGeometry.SSet.realizationChainMap (Y X) Z) 0).isIso_hom
  have eq := DifferentialGeometry.SSet.homologyMap_homology₀ε u Z
  exact eq ▸ (inferInstance : IsIso (SSet.homologyMap u Z 0 ≫
    (TopCat.toSSet.obj (SSet.toTop.obj (Y X))).homology₀ε Z))

private theorem acyclic_bottom (n : ℕ) : IsIso (homologyMap (S X).f n) := by
  cases n with
  | zero =>
    have := cone_aug X
    have := acyclic_aug X
    change IsIso (SSet.homologyMap (literalConeBottomMap X) Z 0)
    let j := literalConeBottomMap X
    have : IsIso (SSet.homologyMap j Z 0 ≫ (CY X).homology₀ε Z) := by
      rw [DifferentialGeometry.SSet.homologyMap_homology₀ε]
      infer_instance
    exact IsIso.of_isIso_comp_right (SSet.homologyMap j Z 0) ((CY X).homology₀ε Z)
  | succ n => exact (acyclic_positive X n).isIso (cone_vanish X _ (by omega)) _

private theorem acyclic_cone (n : ℕ) : IsZero ((coneRelative X).homology n) := by
  apply (exactAt_iff_isZero_homology _ _).mp
  refine (sequence_exact (simplicialCone X) (literalConeBottomMap X)).exactAt_X₃ n ?_ ?_
  · have := acyclic_bottom X n
    infer_instance
  · intro j _
    have := acyclic_bottom X j
    infer_instance

open GeneralSphereT.SimplicialCochain.OrderedSimplicialMap

/- The extension and restriction argument is adapted from the existing
Formalization.Transport.SphereCohomologyVanishing, with acyclicity in
place of a top fundamental class. -/
private abbrev P := literalConeBottomSubcomplex X
private abbrev C := relativeComplex (simplicialCone X) (P X)

omit [ContractibleSpace (SSet.toTop.obj (orderedComplexSSet X))] in
private theorem bottom_read_zero (k : ℕ) (g : (C X).X k ⟶ ModuleCat.of ℤ Q) :
    (coneBottomInclusion X).pullback k (readRelative _ (P X) k g)=0 := by
  ext σ
  obtain ⟨x,rfl⟩ := (nonDegenerateSimplexEquiv X k).surjective σ
  rw [pullback_apply,← nonDegenerateSimplexEquiv_mapNonDegenerate,readRelative_at]
  change g (symbol (P X) ((literalConeBottomMap X).app _ x.val))=0
  rw [symbol_boundary _ _ (show (literalConeBottomMap X).app _ x.val ∈ (P X).obj _ from ⟨x.val,rfl⟩),map_zero]

private theorem closed_extension (k : ℕ) (c : Cochain X k Q) (hc : coboundary X k c=0) :
    ∃ Z : Cochain (simplicialCone X) k Q, coboundary _ k Z=0 ∧ (coneBottomInclusion X).pullback k Z=c := by
  let M := simplicialCone X
  let F := coneBottomInclusion X
  let u := F.extendCochainByZero k c
  let v := coboundary M k u
  have rest : F.pullback (k+1) v=0 := by
    have h := LinearMap.congr_fun (F.pullback_coboundary (G:=Q) k) u
    simpa only [LinearMap.comp_apply,pullback_extendCochainByZero,u,hc] using h
  have vanish : ∀ x ∈ (P X).obj (op ⦋k+1⦌), spatialRead M (k+1) v x.val=0 := by
    rintro _ ⟨a,rfl⟩
    have h := field_bottom X (k+1) (fun i => (v,a.val i))
    change spatialRead M (k+1) v _=spatialRead X (k+1) (F.pullback (k+1) v) a.val at h
    exact h.trans (by rw [rest,spatialRead_simplex,map_zero]; rfl)
  let f := fromRelativeCochain M (P X) (k+1) v
  have closed := fromRelative_closed M (P X) (k+1) v (coboundary_coboundary M k u) vanish
  obtain ⟨g,hg⟩ := primitive_acyclic (acyclic_cone X) f closed
  let w := readRelative M (P X) k g
  have hw : coboundary M k w=v := (readRelative_d M (P X) k g).trans
    ((congrArg (readRelative M (P X) (k+1)) hg).trans (read_fromRelative M (P X) (k+1) v vanish))
  exact ⟨u-w,(map_sub _ _ _).trans (by rw [hw,sub_self]),
    (map_sub _ _ _).trans (by rw [bottom_read_zero,sub_zero,pullback_extendCochainByZero])⟩

omit [ContractibleSpace (SSet.toTop.obj (orderedComplexSSet X))] in
private theorem closed_cone_zero (Z : Cochain (simplicialCone X) 0 Q) (hZ : coboundary _ 0 Z=0) :
    ∃ a : Q, Z=constantCochain _ a := by
  let M := simplicialCone X
  let η := coneApexSimplex M none
  let r := restrictClosedStar M η 0 Z
  have h : closedStarCoboundary M η 0 r=0 := by
    have e := LinearMap.congr_fun (restrictClosedStar_coboundary (G:=Q) M η 0) Z
    exact e.symm.trans ((congrArg (restrictClosedStar M η 1) hZ).trans (map_zero _))
  let a := closedStarAugmentation M η none (mem_coneApexSimplex M none) r
  refine ⟨a,restrictClosedStar_apex_injective M (simplicialCone_isConeAt X) 0 ?_⟩
  rw [restrictClosedStar_constantCochain]
  have e := closedStar_contraction_zero M η none (mem_coneApexSimplex M none) r
  rw [h,map_zero] at e
  exact sub_eq_zero.mp e.symm

/-- Contractible geometric links have vanishing reduced cohomology in every degree. -/
theorem reduced_of_contractible (b : V) (k : ℕ) :
    ReducedCohomologyZeroAt (G:=Q) X b k := by
  cases k with
  | zero =>
    apply le_antisymm _ bot_le
    intro z h
    obtain ⟨Z,hZ,rZ⟩ := closed_extension X 0 z.val h
    obtain ⟨a,rfl⟩ := closed_cone_zero X Z hZ
    have he : constantCochain X a=z.val := rZ
    have atb := DFunLike.congr_fun he (basepointSimplex X b)
    have ha : a=0 := atb.trans z.property
    apply (Submodule.mem_bot _).mpr
    apply Subtype.ext
    rw [← he,ha]
    ext
    rfl
  | succ n =>
    apply le_antisymm
    · rintro _ ⟨w,rfl⟩
      exact coboundary_coboundary X n w
    · intro z h
      obtain ⟨Z,hZ,rZ⟩ := closed_extension X (n+1) z h
      let w := simplicialConeCocyclePrimitive X n Z
      refine ⟨(coneBottomInclusion X).pullback n w,?_⟩
      have e := LinearMap.congr_fun ((coneBottomInclusion X).pullback_coboundary (G:=Q) n) w
      exact e.symm.trans ((congrArg ((coneBottomInclusion X).pullback (n+1)) (coboundary_simplicialConeCocyclePrimitive X n Z hZ)).trans rZ)


#print axioms reduced_of_contractible

end Braiding.Link
