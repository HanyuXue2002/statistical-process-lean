import Braiding.Completion
import Braiding.GeneralRegionRead

/-! Pullback of all-face readings through an intermediate cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace Braiding.Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance liftSimplex (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _
local instance liftFaces : Fintype (NonemptySimplex X) := Fintype.ofFinite _

def fromFaces (n : ℕ) :
    ReadMap (facetRestrictionData (G:=G) X n) (D.data (G:=G) n) where
  move := AddMonoidHom.id _
  state := AddMonoidHom.id _
  square _ := rfl
  carrier σ := (D.covers σ.val σ.property).choose
  label σ f := Finsupp.equivFunOnFinite.symm (fun τ => f ⟨τ.val,D.down _ σ.val
    (D.covers σ.val σ.property).choose_spec _ τ.property (X.isRelLowerSet_faces τ.val.property.1).1⟩)
  field σ f := Finsupp.equivFunOnFinite.symm (fun τ => f ⟨τ.val,D.down _ σ.val
    (D.covers σ.val σ.property).choose_spec _ τ.property (X.isRelLowerSet_faces τ.val.property.1).1⟩)
  readMove _ _ := by ext; rfl
  readState _ _ := by ext; rfl

variable (d n : ℕ) (b : V) (hp : PureInDimension X d) (hq : n < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)

theorem fromFaces_prism (a : NormalizedEMCohomology G (n+1) d) :
    (D.fromFaces (G:=G) n).onClasses (AllFaces.prismEquiv X n d b hq coeff hz hs a) =
      D.regionU d n b hp hq coeff hz hs a := by
  induction a using Quotient.inductionOn with | _ ω =>
    rw [AllFaces.prismEquiv_mk]
    apply Quotient.sound
    apply (classCharacter_eq_iff _ _ _).mpr
    apply (equivalent_iff _ _ _).mpr
    exact fun _ _ => rfl

variable {W : Type} [LinearOrder W] [Fintype W] {Y : AbstractSimplicialComplex W}
variable [Fintype (NonemptySimplex Y)]

def throughRegions (n : ℕ) (r : ReadMap (D.data (G:=G) n) (facetRestrictionData (G:=G) Y n)) :
    ReadMap (facetRestrictionData (G:=G) X n) (facetRestrictionData (G:=G) Y n) where
  move := r.move
  state := r.state
  square := r.square
  carrier σ := r.carrier ((D.fromFaces n (G:=G)).carrier σ)
  label σ f := (D.fromFaces n (G:=G)).label σ (r.label _ f)
  field σ f := (D.fromFaces n (G:=G)).field σ (r.field _ f)
  readMove σ s := by rw [r.readMove,ReadMap.readMove]; rfl
  readState σ a := by rw [r.readState,ReadMap.readState]; rfl

theorem throughRegions_apply (r : ReadMap (D.data (G:=G) n) (facetRestrictionData (G:=G) Y n))
    (a : AllFaces.Classes (G:=G) X n) :
    (D.throughRegions n r).onClasses a = r.onClasses ((D.fromFaces n).onClasses a) := by
  induction a using Quotient.inductionOn with | _ m => rfl

end Braiding.Cover
