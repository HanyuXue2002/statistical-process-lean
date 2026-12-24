import Braiding.Region
import Braiding.Extension

/-! Realization of the comparison on cochains. The cover need not have
disjoint members. Empty members are allowed. -/
noncomputable section
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra GeneralSphereT.Transport
open Extension

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} (D : Cover X I)
variable [Fintype I]
local instance (K : AbstractSimplicialComplex V) : Fintype (NonemptySimplex K) := Fintype.ofFinite _

omit [LinearOrder V] [Fintype I] in
/-- A face table on a completion simplex can read the whole region. -/
theorem contains_region (b : V) (i : I) :
    ∃ σ : NonemptySimplex D.completion, ∀ τ ∈ D.faces i, τ ⊆ σ.val := by
  classical
  let W := Finset.univ.filter (fun v : V => ({v} : Finset V) ∈ D.faces i)
  have h : ∀ τ ∈ D.faces i, τ ⊆ W := fun _ ht _ hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.vertices ht _ hv⟩
  by_cases he : W.Nonempty
  · exact ⟨⟨W,he,i,fun _ hv => (Finset.mem_filter.mp hv).2⟩,h⟩
  · exact ⟨⟨{b},D.completion.singleton_mem _⟩,fun τ ht =>
      (he (((X.isRelLowerSet_faces (D.sub i τ ht)).1).mono (h τ ht))).elim⟩

def intoCompletion (n : ℕ) (b : V) :
    ReadMap (D.data (G:=G) n) (facetRestrictionData (G:=G) D.completion n) where
  move := move D.included n
  state := state D.included n
  square := state_square D.included
  carrier i := (D.contains_region b i).choose
  label i f := Finsupp.equivFunOnFinite.symm (fun τ =>
    f ⟨incl D.included τ.val,(D.contains_region b i).choose_spec _ τ.property⟩)
  field i f := Finsupp.equivFunOnFinite.symm (fun τ =>
    f ⟨incl D.included τ.val,(D.contains_region b i).choose_spec _ τ.property⟩)
  readMove _ _ := by ext; rfl
  readState _ _ := by ext; rfl

/-- This property is automatic for induced subcomplexes. -/
def Induced := ∀ i (τ : Finset V), τ ∈ X → D.contains i τ → τ ∈ D.faces i

/-- Only intersection fillings for the boundaries of missing faces are needed. -/
def Fill := ∀ (n : ℕ) (τ : Simplex D.completion (n+1)), τ.val ∉ X →
  ∀ z : Chain X n, Supported (D.carrier (face τ)) z → ReducedCycle X n z →
    ∃ w : Chain X (n+1), Supported (D.carrier (face τ)) w ∧ boundary X n w = z

def acyclic (hi : D.Induced) (hf : D.Fill) : Carrier X D.completion where
  region := D.carrier
  inside := fun {_ _} h => D.carrier_sub _ h
  lower := fun {_ _ _} h sub ne i hσ => D.down i _ (h i hσ) _ sub ne
  mono := fun {_ _} sub => D.carrier_mono _ _ sub
  contains := fun {_} h i hσ => hi i _ h hσ
  fill := hf

/-- Restrict an all-face multiplier along the carrier extension. -/
def fromCompletion (n : ℕ) (hi : D.Induced) (hf : D.Fill) :
    ReadMap (facetRestrictionData (G:=G) D.completion n) (D.data (G:=G) n) := by
  let C := D.acyclic hi hf
  let j := fun σ : NonemptySimplex D.completion => σ.property.2.choose
  have sub (σ : NonemptySimplex D.completion) : C.region σ ⊆ D.faces (j σ) :=
    fun _ h => h _ σ.property.2.choose_spec
  let L := facetRestrictionData (G:=G) D.completion n
  let M := D.data (G:=G) n
  have r (σ : NonemptySimplex D.completion) := factor (M.primitiveRes (j σ))
    (fun x => L.primitiveRes σ (extendMove C n x))
  have p (σ : NonemptySimplex D.completion) := factor (M.physicalRes (j σ))
    (fun x => L.physicalRes σ (extendState C n x))
  have r' (σ : NonemptySimplex D.completion) := r σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    apply extendMove_local C τ.val
    intro a ha
    exact DFunLike.congr_fun h ⟨a,sub σ (C.mono (σ:=face τ.val) τ.property ha)⟩)
  have p' (σ : NonemptySimplex D.completion) := p σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    apply extendState_local C τ.val
    intro a ha
    exact DFunLike.congr_fun h ⟨a,sub σ (C.mono (σ:=face τ.val) τ.property ha)⟩)
  exact ⟨extendMove C n,extendState C n,extend_square C,j,
    fun σ => (r' σ).choose,fun σ => (p' σ).choose,
    fun σ => (r' σ).choose_spec,fun σ => (p' σ).choose_spec⟩

theorem completion_injective (n : ℕ) (b : V) (hi : D.Induced) (hf : D.Fill) :
    Function.Injective (D.intoCompletion (G:=G) n b).onClasses :=
  ((D.intoCompletion (G:=G) n b).leftInverse (D.fromCompletion (G:=G) n hi hf)
    (move_right_inverse (D.acyclic hi hf) D.included)
    (state_right_inverse (D.acyclic hi hf) D.included)).injective

end Braiding.Cover
