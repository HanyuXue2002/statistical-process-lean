import Braiding.SphereRegion

/-! Group structure of the classification for a cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport

section
variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Fintype F]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable {J : Type*} [Fintype J]
variable {T P : J → Type*} [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (P i)]
variable (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d)
variable (M : FacetRestrictionData (Facet:=J) (CAt:=T) (BAt:=P) d)


local instance : AddCommGroup (Classes L) := (multiplierClassification L).addCommGroup

def Enlargement.addMap (e : Enlargement L M) : Classes L →+ Classes M :=
  AddMonoidHom.mk' e.read.onClasses (by
    intro a b
    let p := multiplierClassification L
    let q := multiplierClassification M
    apply q.injective
    rw [e.pairing,show p (a+b) = p a + p b from p.apply_symm_apply _,
      show q (e.read.onClasses a + e.read.onClasses b) =
        q (e.read.onClasses a) + q (e.read.onClasses b) from q.apply_symm_apply _,
      e.pairing,e.pairing]
    rfl)

end

namespace Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.Transport.Prism
variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _
variable (d n : ℕ) (b : V) (hp : PureInDimension X d) (hq : n < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)

local instance : AddCommGroup (Classes (reverse (D.data (G:=G) n))) :=
  (multiplierClassification _).addCommGroup

local instance : AddCommGroup (Classes (D.data (G:=G) n)) :=
  (multiplierClassification _).addCommGroup

def classification (h : D.Test G d n) :
    NormalizedEMCohomology G (n+1) d ≃+ Classes (reverse (D.data (G:=G) n)) where
  toEquiv := D.regionIso d n b hp hq coeff hz hs h
  map_add' x y := by
    let f := orientedTriangleIso (G:=G) X n d b hp hq coeff hz hs
    let g := Enlargement.addMap _ _ (D.inclusion (G:=G) d n)
    let k := conventionAdd (D.data (G:=G) n)
    change k (g (f (x+y))) = k (g (f x)) + k (g (f y))
    rw [map_add f,map_add g,map_add k]

theorem classification_mk (h : D.Test G d n) (ω : NormalizedCocycle G (n+1) d) :
    ∃ m : Multiplier (reverse (D.data (G:=G) n)),
      D.classification d n b hp hq coeff hz hs h (Quotient.mk _ ω) = Quotient.mk _ m ∧
      ∀ t s a, m.value (t,s,a) = -physicalPrism X n d ω.val coeff (-t) (-s) a :=
  D.regionT_representative d n b hp hq coeff hz hs ω

end Cover
end Braiding
