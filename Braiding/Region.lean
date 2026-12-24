import Braiding.ReadMap
import Formalization.Transport.Simplicial

/-! Region-local transport in the actual cochain model, with no extra
freedom in the background variables. A cover need not be a partition. -/
noncomputable section
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra GeneralSphereT.Transport
namespace Braiding

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V}

structure Cover (X : AbstractSimplicialComplex V) (I : Type) where
  faces : I → Set (Finset V)
  sub : ∀ i τ, τ ∈ faces i → τ ∈ X
  down : ∀ i σ, σ ∈ faces i → ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ faces i
  covers : ∀ σ : Finset V, σ ∈ X → ∃ i, σ ∈ faces i

namespace Cover
variable (D : Cover X I)

def contains (i : I) (σ : Finset V) := ∀ v ∈ σ, ({v} : Finset V) ∈ D.faces i

omit [LinearOrder V] [Fintype V] in
theorem vertices {σ : Finset V} {i : I} (h : σ ∈ D.faces i) : D.contains i σ :=
  fun _ hv => D.down i σ h _ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)

/-- The union of full simplices on the vertex sets of the regions. -/
def completion : AbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∃ i, D.contains i σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne,i,hi⟩
    exact ⟨hne,fun τ h hτ => ⟨hτ,i,fun v hv => hi v (h hv)⟩⟩
  singleton_mem v := by
    obtain ⟨i,hi⟩ := D.covers _ (X.singleton_mem v)
    exact ⟨Finset.singleton_nonempty v,i,D.vertices hi⟩

theorem included : X ≤ D.completion := by
  intro σ hσ
  obtain ⟨i,hi⟩ := D.covers σ hσ
  exact ⟨(X.isRelLowerSet_faces hσ).1,i,D.vertices hi⟩

/-- The minimal intersection containing all the vertices of a completed simplex. -/
def carrier (σ : NonemptySimplex D.completion) : Set (Finset V) :=
  {τ | ∀ i, D.contains i σ.val → τ ∈ D.faces i}

theorem carrier_sub (σ : NonemptySimplex D.completion) {τ} (h : τ ∈ D.carrier σ) : τ ∈ X := by
  obtain ⟨i,hi⟩ := σ.property.2
  exact D.sub i _ (h i hi)

theorem carrier_mono (σ τ : NonemptySimplex D.completion) (h : σ.val ⊆ τ.val) :
    D.carrier σ ⊆ D.carrier τ :=
  fun _ h' i hi => h' i (fun v hv => hi v (h hv))

def cells (n : ℕ) (i : I) : Set (Simplex X n) := {τ | τ.val ∈ D.faces i}

def delete (n : ℕ) (i : I) (τ : D.cells (n+1) i) (v : τ.val.val) : D.cells n i :=
  ⟨eraseVertex X τ.val v.val v.property,
    D.down i _ τ.property _ (Finset.erase_subset _ _)
      (X.isRelLowerSet_faces (eraseVertex X τ.val v.val v.property).property.1).1⟩

def localD (n : ℕ) (i : I) :
    Configuration (D.cells n i) G →+ Configuration (D.cells (n+1) i) G where
  toFun c := Finsupp.equivFunOnFinite.symm fun τ =>
    ∑ v : τ.val.val, incidenceSign X τ.val v.val • c (D.delete n i τ v)
  map_zero' := by ext τ; simp
  map_add' c c' := by ext τ; simp [Finset.sum_add_distrib]

def data (n : ℕ) : FacetRestrictionData (Facet:=I)
    (CAt:=fun i => Configuration (D.cells n i) G)
    (BAt:=fun i => Configuration (D.cells (n+1) i) G) (coboundaryToRange (G:=G) X n) where
  primitiveRes i := coordinateRestriction (D.cells n i)
  physicalRes i := (coordinateRestriction (D.cells (n+1) i)).comp
    (coboundary X n).range.subtype.toAddMonoidHom
  localD i := D.localD n i
  commutes _ := by ext c τ; rfl

variable [Fintype I]
local instance (d : ℕ) : Fintype (Simplex X d) := Fintype.ofFinite _

def index (d : ℕ) (σ : Simplex X d) := (D.covers σ.val σ.property.1).choose

def embed (d n : ℕ) (σ : Simplex X d) (τ : facesIn X n ⟨σ.val,σ.property.1⟩) :
    D.cells n (D.index d σ) :=
  ⟨τ.val,D.down _ σ.val (D.covers σ.val σ.property.1).choose_spec _ τ.property
    (X.isRelLowerSet_faces τ.val.property.1).1⟩

/-- A top-simplex read is a restriction of a region read. -/
def enlarge (d n : ℕ) : ReadMap (topFacetData (G:=G) X d n) (D.data (G:=G) n) where
  move := AddMonoidHom.id _
  state := AddMonoidHom.id _
  square _ := rfl
  carrier := D.index d
  label σ f := Finsupp.equivFunOnFinite.symm (fun τ => f (D.embed d n σ τ))
  field σ f := Finsupp.equivFunOnFinite.symm (fun τ => f (D.embed d (n+1) σ τ))
  readMove _ _ := by ext; rfl
  readState _ _ := by ext; rfl

def inTop (d : ℕ) := ∀ i, ∃ σ : Simplex X d, ∀ τ ∈ D.faces i, τ ⊆ σ.val

def shrink (d n : ℕ) (h : D.inTop d) : ReadMap (D.data (G:=G) n) (topFacetData (G:=G) X d n) where
  move := AddMonoidHom.id _
  state := AddMonoidHom.id _
  square _ := rfl
  carrier i := (h i).choose
  label i f := Finsupp.equivFunOnFinite.symm (fun τ => f ⟨τ.val,(h i).choose_spec _ τ.property⟩)
  field i f := Finsupp.equivFunOnFinite.symm (fun τ => f ⟨τ.val,(h i).choose_spec _ τ.property⟩)
  readMove _ _ := by ext; rfl
  readState _ _ := by ext; rfl

theorem comparable (d n : ℕ) (h : D.inTop d) :
    Function.Bijective (D.enlarge (G:=G) d n).onClasses :=
  ⟨((D.enlarge (G:=G) d n).leftInverse (D.shrink (G:=G) d n h) (fun _ => rfl) (fun _ => rfl)).injective,
    ((D.shrink (G:=G) d n h).leftInverse (D.enlarge (G:=G) d n) (fun _ => rfl) (fun _ => rfl)).surjective⟩

end Cover
end Braiding
