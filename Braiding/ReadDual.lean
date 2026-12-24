import Braiding.ReadDualFinite
import Braiding.AllFaces
import Formalization.PrimitiveQuotientFunctoriality
import Formalization.CoordinateExtension
import Formalization.Transport.PrimitiveClassification

/-! A read map acts on the integral primitive quotient in the direction
opposite to its pullback of multipliers. It suffices to have local
sections of the primitive coordinate projections. The local physical
readouts need not be additive or defined by extending a global cochain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace Braiding.ReadMap
section Pushforward
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport
open FacetRestrictionData

section Primitive
variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable {C' B' J : Type*} [AddCommGroup C'] [AddCommGroup B']
variable {T P : J → Type*} [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (P i)]
variable {δ : C' →+ B'}
variable {L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d}
variable {M : FacetRestrictionData (Facet:=J) (CAt:=T) (BAt:=P) δ}

/-- Only d and its primitive restrictions occur in Zprim and Bprim. -/
private def primitivePart (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d) :
    FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d where
  primitiveRes := L.primitiveRes
  physicalRes _ := 0
  localD _ := 0
  commutes _ := by ext; simp

variable (r : ReadMap L M) (s : ∀ i, T i →+ C')
  (hs : ∀ i v, M.primitiveRes i (s i v) = v)

private def primitiveHom (hs : ∀ i v, M.primitiveRes i (s i v) = v) :
    FacetRestrictionHom (primitivePart M) (primitivePart L) where
  primitiveMap := r.move
  physicalMap := r.state
  commutes := AddMonoidHom.ext r.square
  facetMap := r.carrier
  localPrimitiveMap i := (L.primitiveRes i).comp (r.move.comp (s (r.carrier i)))
  localPhysicalMap _ := 0
  primitiveRes_commutes i := by
    apply AddMonoidHom.ext
    intro v
    change L.primitiveRes i (r.move v) =
      L.primitiveRes i (r.move (s (r.carrier i) (M.primitiveRes (r.carrier i) v)))
    rw [← r.readMove, ← r.readMove, hs]
  physicalRes_commutes i := by ext; simp [primitivePart]
  localD_commutes i := by ext; simp [primitivePart]

/-- Pushforward on the literal integral quotient T'. -/
def onPrimitive : TPrime M →ₗ[ℤ] TPrime L :=
  FacetRestrictionHom.mapTPrime (L₁:=primitivePart M) (L₂:=primitivePart L) (primitiveHom r s hs)

def onCycles : Zprim M →ₗ[ℤ] Zprim L :=
  FacetRestrictionHom.mapZprim (L₁:=primitivePart M) (L₂:=primitivePart L) (primitiveHom r s hs)

theorem onPrimitive_mk (z : Zprim M) :
    onPrimitive r s hs ((BprimInZprim M).mkQ z) =
      (BprimInZprim L).mkQ (onCycles r s hs z) := rfl

theorem onCycles_apply (z : Zprim M) :
    (onCycles r s hs z).val.val = mapDist r.move z.val.val := rfl
end Primitive

variable {I I' G G' B B' F J : Type*} [LinearOrder I] [Fintype I]
  [LinearOrder I'] [Fintype I'] [AddCommGroup G] [AddCommGroup G']
  [AddCommGroup B] [AddCommGroup B'] [Fintype F] [Fintype J]
variable {U : F → Set I} {U' : J → Set I'}
variable {A : F → Type*} {P : J → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (P i)]
variable {d : Configuration I G →+ B} {δ : Configuration I' G' →+ B'}
variable {L : FacetRestrictionData (Facet:=F) (CAt:=fun i => Configuration (U i) G) (BAt:=A) d}
variable {M : FacetRestrictionData (Facet:=J) (CAt:=fun i => Configuration (U' i) G') (BAt:=P) δ}
variable (r : ReadMap L M) (s : ∀ i, Configuration (U' i) G' →+ Configuration I' G')
  (hs : ∀ i v, M.primitiveRes i (s i v) = v)

omit [LinearOrder I] [LinearOrder I'] [Fintype I] [Fintype I'] in
/-- Pullback of a multiplier corresponds to dualizing the pushforward on T'. -/
theorem pull_represents (m : Multiplier L) (χ : TPrime L →ₗ[ℤ] Phase)
    (hm : Represents L m χ) : Represents M (r.pull m) (χ.comp (r.onPrimitive s hs)) := by
  obtain ⟨h,hh,hχ⟩ := hm
  refine ⟨fun v a => h (r.move v) (r.state a), ?_, ?_⟩
  · funext x
    simp only [pull, hh, curvature, map_add, r.square]
  · intro z
    rw [LinearMap.comp_apply, onPrimitive_mk, hχ, onCycles_apply]
    simp only [map_zero]
    have he : (evaluate (fun v => h v 0)).comp (mapDist r.move) =
        evaluate (fun v => h (r.move v) 0) := by
      ext v
      simp
    exact LinearMap.congr_fun he z.val.val

theorem primitive_pairing (hres : ∀ i, L.primitiveRes i = coordinateRestriction (U i))
    (D : RelativePrimitiveSectionData U L) (hd : Function.Surjective d)
    (hc : ∀ v, (∀ i, L.primitiveRes i v = 0) → v = 0)
    (hres' : ∀ i, M.primitiveRes i = coordinateRestriction (U' i))
    (D' : RelativePrimitiveSectionData U' M) (hd' : Function.Surjective δ)
    (hc' : ∀ v, (∀ i, M.primitiveRes i v = 0) → v = 0)
    (a : Classes L) :
    primitiveClassification M hres' D' hd' hc' (r.onClasses a) =
      (primitiveClassification L hres D hd hc a).comp (r.onPrimitive s hs) := by
  induction a using Quotient.inductionOn with | _ m =>
    obtain ⟨h,χ,hh,hχ⟩ := exists_primitive_character L m hd
    have hm : Represents L m χ := ⟨h,funext (fun ⟨t,u,a⟩ => hh t u a),hχ⟩
    rw [primitiveClassification_mk L hres D hd hc m χ hm]
    exact primitiveClassification_mk M hres' D' hd' hc' (r.pull m) _
      (r.pull_represents s hs m χ hm)
end Pushforward


/-! A read map between two oriented homology spheres of the same
dimension gives a bijection of multiplier classes as soon as it is
injective, for any finite coefficient group. The index sets contain
all nonempty simplices. No purity hypothesis is needed. -/
set_option maxHeartbeats 2500000
open OpenDisk GeneralSphereT GeneralSphereT.Transport GeneralSphereT.Transport.Prism
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra FacetRestrictionData
open PhaseDuality RelativeChains
variable {V W G : Type} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
  [AddCommGroup G] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W} {n : ℕ}

local instance {U : Type} [LinearOrder U] [Fintype U] (Z : AbstractSimplicialComplex U) (k : ℕ) :
    Fintype (Simplex Z k) := Fintype.ofFinite _
local instance {U : Type} [LinearOrder U] [Fintype U] (Z : AbstractSimplicialComplex U) (k : ℕ) :
    LinearOrder (Simplex Z k) := uniformSimplexColexOrder Z k
local instance {U : Type} [LinearOrder U] [Fintype U] (Z : AbstractSimplicialComplex U) :
    Fintype (NonemptySimplex Z) := Fintype.ofFinite _

variable (r : ReadMap (facetRestrictionData (G:=G) X n) (facetRestrictionData (G:=G) Y n))

def onAllProcesses : TPrime (facetRestrictionData (G:=G) Y n) →ₗ[ℤ]
    TPrime (facetRestrictionData (G:=G) X n) :=
  r.onPrimitive (fun σ => coordinateExtension (facesIn Y n σ))
    (fun σ u => coordinateRestriction_coordinateExtension (facesIn Y n σ) u)

theorem allFaces_pairing (a : Classes (facetRestrictionData (G:=G) X n)) :
    AllFaces.allClasses Y n (r.onClasses a) =
      (AllFaces.allClasses X n a).comp r.onAllProcesses :=
  r.primitive_pairing (fun σ => coordinateExtension (facesIn Y n σ))
    (fun σ u => coordinateRestriction_coordinateExtension (facesIn Y n σ) u)
    (fun _ => rfl) (simplicialRelativePrimitiveSectionData X n)
    (facetCoboundary_surjective X n) (AllFaces.allCover X n)
    (fun _ => rfl) (simplicialRelativePrimitiveSectionData Y n)
    (facetCoboundary_surjective Y n) (AllFaces.allCover Y n) a

theorem onClasses_bijective_of_injective [Finite G] (b : V) (b' : W) (d : ℕ)
    (hn : n < d) (cX : Simplex X d → ℤ) (zX : boundary (orientedFacets X d cX) = 0)
    (hX : IsRelativeHomologySphere X d cX zX)
    (cY : Simplex Y d → ℤ) (zY : boundary (orientedFacets Y d cY) = 0)
    (hY : IsRelativeHomologySphere Y d cY zY) (hi : Function.Injective r.onClasses) :
    Function.Bijective r.onClasses := by
  have : Finite (Cochain X n G) := Finite.of_equiv (Simplex X n → G)
    Finsupp.equivFunOnFinite.symm
  have : Module.Finite ℤ (TPrime (facetRestrictionData (G:=G) X n)) :=
    primitive_finite (facetRestrictionData X n)
  let e := (AllFaces.processes (G:=G) Y n d b' hn cY zY hY).trans
    (AllFaces.processes (G:=G) X n d b hn cX zX hX).symm
  exact dual_bijective_of_injective e r.onAllProcesses (AllFaces.allClasses X n)
    (AllFaces.allClasses Y n) r.onClasses r.allFaces_pairing hi

#print axioms onClasses_bijective_of_injective

end Braiding.ReadMap
