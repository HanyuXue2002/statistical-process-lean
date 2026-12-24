import Braiding.Comparison
import Braiding.Region
import Braiding.Convention
import Formalization.Transport.TriangulatedSphere

/-!
The region map of Theorem 5.5 in both sign conventions. The exact
integer criterion works for every cover and involves no choices of
extensions of cochains to another complex.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Cover
open OpenDisk GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism
variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} [Fintype I] (D : Cover X I)
local instance (k : ℕ) : Fintype (Simplex X k) := Fintype.ofFinite _

def inclusion (d n : ℕ) :
    Enlargement (topFacetData (G:=G) X d n) (D.data (G:=G) n) :=
  ⟨D.enlarge d n,fun _ => rfl,fun _ => rfl⟩

def Test (G : Type) [AddCommGroup G] (d n : ℕ) : Prop :=
  let L := topFacetData (G:=G) X d n
  let M := D.data (G:=G) n
  K M ⊓ relations L = relations M ∧ K M ⊔ relations L = K L

variable (d n : ℕ) (b : V) (hp : PureInDimension X d) (hq : n < d)
variable (coeff : Simplex X d → ℤ) (hz : boundary (orientedFacets X d coeff) = 0)
variable (hs : IsRelativeHomologySphere X d coeff hz)

/-- The map prior to converting from hopping to gauge transformations. -/
def regionU : NormalizedEMCohomology G (n+1) d → Classes (D.data (G:=G) n) :=
  (D.enlarge (G:=G) d n).onClasses ∘ orientedTriangleIso X n d b hp hq coeff hz hs

def regionT : NormalizedEMCohomology G (n+1) d → Classes (reverse (D.data (G:=G) n)) :=
  convention (D.data n) ∘ D.regionU d n b hp hq coeff hz hs

theorem regionT_representative (ω : NormalizedCocycle G (n+1) d) :
    ∃ m : Multiplier (reverse (D.data (G:=G) n)),
      D.regionT d n b hp hq coeff hz hs (Quotient.mk _ ω) = Quotient.mk _ m ∧
      ∀ t s a, m.value (t,s,a) = -physicalPrism X n d ω.val coeff (-t) (-s) a := by
  let m := physicalPrismMultiplier X n d b
    (reducedExact_of_orientation X d coeff hz hs b n hq)
    ω.val ω.property.1 ω.property.2 coeff hz
  exact ⟨asT ((D.enlarge (G:=G) d n).pull m),rfl,fun _ _ _ => rfl⟩

theorem criterion :
    Function.Bijective (D.regionT (G:=G) d n b hp hq coeff hz hs) ↔ D.Test G d n := by
  let e := (orientedTriangleIso (G:=G) X n d b hp hq coeff hz hs).toEquiv
  change Function.Bijective (convention _ ∘ ((D.enlarge (G:=G) d n).onClasses ∘ e)) ↔ _
  rw [Equiv.comp_bijective,Equiv.bijective_comp]
  exact (D.inclusion (G:=G) d n).criterion

/-- No extra test is needed for regions contained in individual top simplices. -/
theorem test_of_inTop (h : D.inTop d) : D.Test G d n :=
  (D.inclusion (G:=G) d n).criterion.mp (D.comparable d n h)

def regionIso (h : D.Test G d n) :
    NormalizedEMCohomology G (n+1) d ≃ Classes (reverse (D.data (G:=G) n)) :=
  Equiv.ofBijective _ ((D.criterion d n b hp hq coeff hz hs).mpr h)

include b hp hq hz hs in
/-- Every multiplier is carried to one standard multiplier by a single local
basis change, and the cohomology class is unique even though representatives
and the basis change need not be unique. -/
theorem unique_standard (h : D.Test G d n) (m : Multiplier (reverse (D.data (G:=G) n))) :
    ∃! x : NormalizedEMCohomology G (n+1) d,
      ∃ ω : NormalizedCocycle G (n+1) d, Quotient.mk _ ω = x ∧
        Equivalent (reverse (D.data (G:=G) n)) m.value
          (fun u => -physicalPrism X n d ω.val coeff (-u.1) (-u.2.1) u.2.2) := by
  let e := D.regionIso d n b hp hq coeff hz hs h
  have eq (ω : NormalizedCocycle G (n+1) d) :
      Equivalent (reverse (D.data (G:=G) n)) m.value
        (fun u => -physicalPrism X n d ω.val coeff (-u.1) (-u.2.1) u.2.2) ↔
        Quotient.mk _ m = e (Quotient.mk _ ω) := by
    obtain ⟨k,hk,v⟩ := D.regionT_representative d n b hp hq coeff hz hs ω
    have he : e (Quotient.mk _ ω) = Quotient.mk _ k := hk
    have hv : (fun u => -physicalPrism X n d ω.val coeff (-u.1) (-u.2.1) u.2.2) = k.value :=
      funext (fun x => (v _ _ _).symm)
    rw [he,hv,← classCharacter_eq_iff]
    exact ⟨fun h' => Quotient.sound h',fun h' => Quotient.exact h'⟩
  obtain ⟨x,hx⟩ := e.surjective (Quotient.mk _ m)
  obtain ⟨ω,rfl⟩ := Quotient.exists_rep x
  refine ⟨_,⟨ω,rfl,(eq ω).mpr hx.symm⟩,?_⟩
  rintro _ ⟨η,rfl,hη⟩
  exact e.injective (((eq η).mp hη).symm.trans hx.symm)

end Braiding.Cover
