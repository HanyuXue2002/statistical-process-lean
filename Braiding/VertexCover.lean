import Braiding.Transfer
import Formalization.SimplicialConeContraction

/-!
# Vertex labels on connected regions

In degree zero completion adds no labels. A background in the vacuum orbit
is the gradient of a vertex labeling. On each connected region its edge
values determine that labeling up to one additive constant. Consequently
they determine its values on every new edge of the completed simplex.
-/
noncomputable section
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra GeneralSphereT.Transport
open Extension

variable {V G I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X Y : AbstractSimplicialComplex V} (D : Cover X I)

/-- Two vertices of a region can be joined by a finite edge path in that
region. The path of length zero is allowed. Empty members are harmless. -/
def EdgeConnected : Prop :=
  ∀ (i : I) (x y : V), ({x} : Finset V) ∈ D.faces i → ({y} : Finset V) ∈ D.faces i →
    Relation.ReflTransGen (fun a b : V => a ≠ b ∧ ({a,b} : Finset V) ∈ D.faces i) x y

def point (K : AbstractSimplicialComplex V) (x : V) : Simplex K 0 :=
  ⟨{x}, K.singleton_mem x, by simp⟩

omit [LinearOrder V] [Fintype V] in
private theorem point_eq (σ : Simplex Y 0) {x : V} (hx : x ∈ σ.val) :
    σ = point Y x := by
  apply Subtype.ext
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp σ.property.2
  have hxy : x = y := by simpa [hy] using hx
  exact hy.trans (by rw [hxy]; rfl)

/-- Equality of endpoint labels is equivalent to vanishing of the edge
value. The incidence sign drops out without a choice of edge orientation. -/
theorem edge_zero_iff (u : Cochain Y 0 G) (τ : Simplex Y 1)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ τ.val) (hy : y ∈ τ.val) :
    coboundary Y 0 u τ = 0 ↔ u (point Y x) = u (point Y y) := by
  let j : τ.val := ⟨y, hy⟩
  have he : eraseVertex Y τ j.val j.property = point Y x :=
    point_eq _ (Finset.mem_erase.mpr ⟨hxy,hx⟩)
  rw [← coboundary_sub_constantCochain Y u (u (point Y y)), coboundary_apply,
    Finset.sum_eq_single j]
  · rw [he, Finsupp.sub_apply, constantCochain_apply]
    constructor
    · intro h
      have hh := congrArg (fun z : G => incidenceSign Y τ j.val • z) h
      change incidenceSign Y τ j.val • (incidenceSign Y τ j.val •
        (u (point Y x) - u (point Y y))) = incidenceSign Y τ j.val • (0 : G) at hh
      rw [smul_smul, incidenceSign_sq, one_smul, smul_zero] at hh
      exact sub_eq_zero.mp hh
    · intro h
      rw [h, sub_self, smul_zero]
  · intro k _ hkj
    have hyk : y ≠ k.val := fun h => hkj (Subtype.ext h.symm)
    have he' : eraseVertex Y τ k.val k.property = point Y y :=
      point_eq _ (Finset.mem_erase.mpr ⟨hyk,hy⟩)
    rw [he', Finsupp.sub_apply, constantCochain_apply, sub_self, smul_zero]
  · simp

/-- Agreement on the original edges of one region implies agreement on
every edge between its vertices, for exact backgrounds. -/
theorem completed_edge (hc : D.EdgeConnected) (i : I)
    (A B : CoboundaryGroup (G:=G) D.completion 0)
    (h : ∀ τ : Simplex X 1, τ.val ∈ D.faces i →
      A.val (incl D.included τ) = B.val (incl D.included τ))
    (τ : Simplex D.completion 1) (ht : D.contains i τ.val) :
    A.val τ = B.val τ := by
  obtain ⟨_, u, rfl⟩ := A
  obtain ⟨_, v, rfl⟩ := B
  change ∀ σ : Simplex X 1, σ.val ∈ D.faces i →
      coboundary D.completion 0 u (incl D.included σ) =
      coboundary D.completion 0 v (incl D.included σ) at h
  change coboundary D.completion 0 u τ = coboundary D.completion 0 v τ
  have edge (a b : V) (hab : a ≠ b) (hm : ({a,b} : Finset V) ∈ D.faces i) :
      (u-v) (point D.completion a) = (u-v) (point D.completion b) := by
    let e : Simplex X 1 := ⟨{a,b}, D.sub i _ hm, Finset.card_pair hab⟩
    apply (edge_zero_iff (u-v) (incl D.included e) hab
      (show a ∈ ({a,b} : Finset V) by simp) (show b ∈ ({a,b} : Finset V) by simp)).mp
    rw [map_sub, Finsupp.sub_apply, h e hm, sub_self]
  obtain ⟨x,y,hxy,hτ⟩ := Finset.card_eq_two.mp τ.property.2
  have hx : x ∈ τ.val := by simp [hτ]
  have hy : y ∈ τ.val := by simp [hτ]
  have he : (u-v) (point D.completion x) = (u-v) (point D.completion y) := by
    have go : ∀ a b : V,
        Relation.ReflTransGen (fun c d : V => c ≠ d ∧ ({c,d} : Finset V) ∈ D.faces i) a b →
        (u-v) (point D.completion a) = (u-v) (point D.completion b) := by
      intro a b p
      induction p with
      | refl => rfl
      | tail _ step ih => exact ih.trans (edge _ _ step.1 step.2)
    exact go x y (hc i x y (ht x hx) (ht y hy))
  have hz := (edge_zero_iff (u-v) τ hxy hx hy).mpr he
  rw [map_sub, Finsupp.sub_apply] at hz
  exact sub_eq_zero.mp hz

/-- A vertex cochain on X already labels all vertices of its completion. -/
def vertexMove : Cochain X 0 G →+ Cochain D.completion 0 G where
  toFun u := Finsupp.equivFunOnFinite.symm fun τ =>
    u (Carrier.oldSimplex τ (Carrier.old_vertex X τ))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

theorem move_vertexMove (u : Cochain X 0 G) :
    move D.included 0 (D.vertexMove u) = u := by
  ext σ
  rfl

theorem vertexMove_move (u : Cochain D.completion 0 G) :
    D.vertexMove (move D.included 0 u) = u := by
  ext σ
  rfl

theorem vertex_state_bijective (hc : D.EdgeConnected) :
    Function.Bijective (state (G:=G) D.included 0) := by
  constructor
  · intro A B he
    apply Subtype.ext
    apply Finsupp.ext
    intro τ
    obtain ⟨i,hi⟩ := τ.property.1.2
    apply D.completed_edge hc i A B _ τ hi
    exact fun σ _ => DFunLike.congr_fun (congrArg Subtype.val he) σ
  · intro A
    obtain ⟨u,rfl⟩ := coboundaryToRange_surjective X 0 A
    refine ⟨coboundaryToRange D.completion 0 (D.vertexMove u), ?_⟩
    rw [state_square, move_vertexMove]

def vertexState (hc : D.EdgeConnected) :
    CoboundaryGroup (G:=G) X 0 →+ CoboundaryGroup (G:=G) D.completion 0 :=
  (AddEquiv.ofBijective _ (D.vertex_state_bijective (G:=G) hc)).symm.toAddMonoidHom

theorem state_vertexState (hc : D.EdgeConnected) (A : CoboundaryGroup (G:=G) X 0) :
    state D.included 0 (D.vertexState hc A) = A :=
  (AddEquiv.ofBijective _ (D.vertex_state_bijective (G:=G) hc)).apply_symm_apply A

theorem vertexState_state (hc : D.EdgeConnected)
    (A : CoboundaryGroup (G:=G) D.completion 0) :
    D.vertexState hc (state D.included 0 A) = A :=
  (AddEquiv.ofBijective _ (D.vertex_state_bijective (G:=G) hc)).symm_apply_apply A

theorem vertex_square (hc : D.EdgeConnected) (u : Cochain X 0 G) :
    D.vertexState hc (coboundaryToRange X 0 u) =
    coboundaryToRange D.completion 0 (D.vertexMove u) := by
  apply (D.vertex_state_bijective hc).injective
  rw [state_vertexState, state_square, move_vertexMove]

variable [Fintype I]
local instance (K : AbstractSimplicialComplex V) : Fintype (NonemptySimplex K) := Fintype.ofFinite _

/-- In degree zero there is a local inverse on the completed reads. -/
def vertexFromCompletion (hc : D.EdgeConnected) :
    ReadMap (facetRestrictionData (G:=G) D.completion 0) (D.data (G:=G) 0) := by
  let j := fun σ : NonemptySimplex D.completion => σ.property.2.choose
  have inc (σ : NonemptySimplex D.completion) : D.contains (j σ) σ.val :=
    σ.property.2.choose_spec
  let L := facetRestrictionData (G:=G) D.completion 0
  let M := D.data (G:=G) 0
  have r (σ : NonemptySimplex D.completion) := factor (M.primitiveRes (j σ))
    (fun x => L.primitiveRes σ (D.vertexMove x))
  have p (σ : NonemptySimplex D.completion) := factor (M.physicalRes (j σ))
    (fun x => L.physicalRes σ (D.vertexState hc x))
  have r' (σ : NonemptySimplex D.completion) := r σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    have hτ : τ.val.val ∈ D.faces (j σ) := by
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp τ.val.property.2
      rw [hx]
      exact inc σ x (τ.property (by simp [hx]))
    exact DFunLike.congr_fun h
      ⟨Carrier.oldSimplex τ.val (Carrier.old_vertex X τ.val), hτ⟩)
  have p' (σ : NonemptySimplex D.completion) := p σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    apply D.completed_edge hc (j σ) (D.vertexState hc u) (D.vertexState hc v) _ τ.val
      (fun x hx => inc σ x (τ.property hx))
    intro a ha
    change (state D.included 0 (D.vertexState hc u)).val a =
      (state D.included 0 (D.vertexState hc v)).val a
    rw [state_vertexState, state_vertexState]
    exact DFunLike.congr_fun h ⟨a,ha⟩)
  exact ⟨D.vertexMove,D.vertexState hc,D.vertex_square hc,j,
    fun σ => (r' σ).choose,fun σ => (p' σ).choose,
    fun σ => (r' σ).choose_spec,fun σ => (p' σ).choose_spec⟩

/-- Full comparison on classes for q = 1. Only connectivity within
each member is used. Intersections are allowed to be disconnected. -/
theorem vertex_completion_bijective (b : V) (hc : D.EdgeConnected) :
    Function.Bijective (D.intoCompletion (G:=G) 0 b).onClasses := by
  let f := D.intoCompletion (G:=G) 0 b
  let g := D.vertexFromCompletion (G:=G) hc
  exact ⟨(f.leftInverse g D.move_vertexMove (D.state_vertexState hc)).injective,
    (g.leftInverse f D.vertexMove_move (D.vertexState_state hc)).surjective⟩

theorem vertex_completion_injective (b : V) (hc : D.EdgeConnected) :
    Function.Injective (D.intoCompletion (G:=G) 0 b).onClasses :=
  (D.vertex_completion_bijective b hc).injective

#print axioms vertex_completion_bijective
#print axioms vertex_completion_injective
end Braiding.Cover
