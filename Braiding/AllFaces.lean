import Formalization.Transport.SpherePrismIso
import Formalization.Transport.SphereCohomologyVanishing

/-!
# Transport classification using every nonempty face

The local index set is all nonempty simplices, so a lower-dimensional
maximal face need not be contained in a d-simplex. Only the oriented
cycle used for integration is d-dimensional. We build the classification
directly from the primitive character pairing and prove its value on
each representative. Here q is the *primitive* degree (paper degree q+1).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Braiding.AllFaces
open OpenDisk GeneralSphereT GeneralSphereT.Transport GeneralSphereT.Transport.Prism
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra FacetRestrictionData
open GeneralSphereT.StandardModels PhaseDuality RelativeChains

variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable (X : AbstractSimplicialComplex V) (q d : ℕ)
local instance (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _
local instance (k : ℕ) : LinearOrder (Simplex X k) := uniformSimplexColexOrder X k
local instance : Fintype (NonemptySimplex X) := Fintype.ofFinite _

/-- Restriction to all faces separates the primitive coordinates, even
when some maximal faces are smaller than the integration dimension. -/
theorem allCover (v : Cochain X q G) (hv : ∀ i, (facetRestrictionData X q).primitiveRes i v = 0) :
    v = 0 := by
  ext η
  obtain ⟨σ,hσ⟩ := facetRestrictionData_cover X q η
  exact DFunLike.congr_fun (hv σ) ⟨η,hσ⟩

abbrev Classes := Quotient (localEquivalence (facetRestrictionData (G:=G) X q))

def allClasses : Classes (G:=G) X q ≃ (TPrime (facetRestrictionData (G:=G) X q) →ₗ[ℤ] Phase) :=
  primitiveClassification (facetRestrictionData X q) (fun _ => rfl)
    (simplicialRelativePrimitiveSectionData X q) (facetCoboundary_surjective X q) (allCover X q)

/-- Extend an actual multiplier by zero on every unused face. -/
def liftTop (m : SimplicialMultiplier (G:=G) X d q) :
    Multiplier (facetRestrictionData (G:=G) X q) where
  value := m.value
  assoc := m.assoc
  zz := m.zz
  localTable := by
    classical
    obtain ⟨f,hf⟩ := m.localTable
    let e : Simplex X d → NonemptySimplex X := fun σ => ⟨σ.val,σ.property.1⟩
    have he : Function.Injective e :=
      fun _ _ h => Subtype.ext (congrArg (fun σ : NonemptySimplex X => σ.val) h)
    let g : TwoSlot (fun σ : NonemptySimplex X => Configuration (facesIn X q σ) G)
        (fun σ => Configuration (facesIn X (q+1) σ) G) → Phase :=
      fun ⟨σ,t,s,a⟩ => if h : σ.val.card = d+1 then
        f ⟨⟨σ.val,σ.property,h⟩,t,s,a⟩ else 0
    refine ⟨g,fun x => ?_⟩
    rw [hf]
    simp only [triangleRead,map_sum]
    apply Fintype.sum_of_injective e he
    · intro σ hσ
      have h : σ.val.card ≠ d+1 := fun h => hσ ⟨⟨σ.val,σ.property,h⟩,rfl⟩
      split <;> simp [g,h]
    · intro σ
      change evaluate f (if (topFacetData (G:=G) X d q).primitiveRes σ x.1 = 0 ∨
          (topFacetData (G:=G) X d q).primitiveRes σ x.2.1 = 0 then _ else _) = _
      simp only [topFacetData,facetRestrictionData,e]
      split <;> simp [g,σ.property.2]

variable (b : V) (hq : q < d) (coeff : Simplex X d → ℤ)
    (hz : boundary (orientedFacets X d coeff) = 0)
    (hs : IsRelativeHomologySphere X d coeff hz)

def representative (ω : NormalizedCocycle G (q+1) d) :
    Multiplier (facetRestrictionData (G:=G) X q) :=
  liftTop X q d (physicalPrismMultiplier X q d b
    (reducedExact_of_orientation X d coeff hz hs b q hq) ω.val ω.property.1 ω.property.2 coeff hz)

@[simp] theorem representative_value (ω : NormalizedCocycle G (q+1) d)
    (t s : Cochain X q G) (a : State (G:=G) X q) :
    (representative X q d b hq coeff hz hs ω).value (t,s,a) =
      physicalPrism X q d ω.val coeff t s a := rfl


include hq hs in
private theorem lower : LowerExact (G:=G) X b q := by
  cases q with
  | zero => trivial
  | succ n => exact reducedExact_of_orientation X d coeff hz hs b n (by omega)

private def lifts : ConeLifts (G:=G) X q :=
  coherentConeLifts X q b
    (reducedExact_of_orientation (G:=ShiftEvaluations (G:=G) X q) X d coeff hz hs b q hq)

def processes :
    TPrime (facetRestrictionData (G:=G) X q) ≃ₗ[ℤ] CycleClasses (G:=G) (q+1) d :=
  (processHomologyEquiv X q d (lifts X q d b hq coeff hz hs) coeff hz b
    (reducedExact_of_orientation X d coeff hz hs b q hq)
    (lower X q d b hq coeff hz hs) hs).trans (altEMEquiv (q+1) d)

/-- The pairing uses the same cone primitive, now on the all-face quotient.
No identification with a quotient on d-simplices is made. -/
theorem pairing (ω : NormalizedCocycle G (q+1) d) :
    allClasses X q (Quotient.mk _ (representative X q d b hq coeff hz hs ω)) =
      (cocycleCharacter (q+1) d ω).comp (processes X q d b hq coeff hz hs).toLinearMap := by
  let L := facetRestrictionData (G:=G) X q
  let E := lifts (G:=G) X q d b hq coeff hz hs
  let m := representative X q d b hq coeff hz hs ω
  let h := conePrimitive X q d E ω.val coeff
  have hh : ∀ t s a, m.value (t,s,a)=h s a+h t (a+coboundaryToRange X q s)-h (s+t) a :=
    conePrimitive_curvature X q d E ω.val ω.property.1 coeff hz
  let χ := restrictCharacter (Bprim L) (Zprim L) ⟨_,primitive_annihilates L m h hh⟩
  have hr : Represents L m χ := ⟨h,funext (fun ⟨t,s,a⟩ => hh t s a),fun _ => rfl⟩
  rw [allClasses,primitiveClassification_mk _ _ _ _ _ _ χ hr]
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (BprimInZprim L).mkQ_surjective y
  have he : χ ((BprimInZprim L).mkQ z) =
      evaluate (fun v => coneEdge X q d ω.val coeff 0 (E.lift v)) z.val.val := by
    change evaluate (fun v => conePrimitive X q d E ω.val coeff v 0) z.val.val = _
    apply congrArg (fun φ : Cochain X q G → Phase => evaluate φ z.val.val)
    funext v
    simpa only [map_zero,zero_add,E.zero] using conePrimitive_on_primitive X q d E ω.val coeff v 0
  rw [he]
  let hc := reducedExact_of_orientation (G:=G) X d coeff hz hs b q hq
  let hl := lower (G:=G) X q d b hq coeff hz hs
  change _ = cocycleCharacter (q+1) d ω (altEMEquiv (q+1) d
    (processHomologyEquiv X q d E coeff hz b hc hl hs ((BprimInZprim L).mkQ z)))
  rw [processHomologyEquiv_mk]
  refine Eq.trans ?_ (altEM_pairing (q+1) d ω (projectedWitness X q d E coeff hz z)).symm
  exact (witness_measures X q d E coeff z.val ω.val).symm.trans
    ((evaluate_reduction (q+1) d ω _).symm.trans
      (congrArg (fun x : RedDist (EM G (q+1) (d+2)) => evaluate ω.val x.val)
        (projectedWitness_val X q d E coeff hz z).symm))

/-- Classification on the genuine all-face multiplier quotient. -/
def prismEquiv : NormalizedEMCohomology G (q+1) d ≃ Classes (G:=G) X q :=
  let e := processes (G:=G) X q d b hq coeff hz hs
  (normalizedCharacterEquiv (q+1) d).trans
    ((e.symm.arrowCongr (LinearEquiv.refl ℤ Phase)).toEquiv.trans (allClasses X q).symm)

@[simp] theorem prismEquiv_mk (ω : NormalizedCocycle G (q+1) d) :
    prismEquiv X q d b hq coeff hz hs (Quotient.mk _ ω) =
      Quotient.mk _ (representative X q d b hq coeff hz hs ω) := by
  apply (allClasses X q).injective
  rw [pairing]
  exact (allClasses X q).apply_symm_apply ((cocycleCharacter (q+1) d ω).comp
      (processes X q d b hq coeff hz hs).toLinearMap)

end Braiding.AllFaces
