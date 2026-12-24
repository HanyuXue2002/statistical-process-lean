import Formalization.SimplicialDegreeZero
import Formalization.SimplicialCoboundarySquare

/-!
# Restriction and acyclic carriers for finite ordered cochains

The inclusion X ≤ Y keeps the ordered vertex set fixed. Every vertex of Y
already belongs to X. Chains have integral coefficients. The row of the chain
projection at a new simplex will be chosen by filling a reduced cycle inside
its carrier.
-/
noncomputable section
namespace Braiding.Extension
open GeneralSphereT.SimplicialCochain

variable {V G H : Type*} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup H]
variable {X Y : AbstractSimplicialComplex V} {n : ℕ}

abbrev Face (K : AbstractSimplicialComplex V) := {s : Finset V // s ∈ K}

def face {K : AbstractSimplicialComplex V} (σ : Simplex K n) : Face K :=
  ⟨σ.val, σ.property.1⟩

def incl (h : X ≤ Y) (σ : Simplex X n) : Simplex Y n :=
  ⟨σ.val, h σ.property.1, σ.property.2⟩

/-- Literal restriction along the inclusion, with no change of orientations. -/
def move (h : X ≤ Y) (n : ℕ) : Cochain Y n G →+ Cochain X n G where
  toFun u := Finsupp.equivFunOnFinite.symm fun σ => u (incl h σ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [LinearOrder V] in
@[simp] theorem move_apply (h : X ≤ Y) (u : Cochain Y n G) (σ : Simplex X n) :
    move h n u σ = u (incl h σ) := rfl

theorem move_coboundary (h : X ≤ Y) (u : Cochain Y n G) :
    move h (n + 1) (coboundary Y n u) = coboundary X n (move h n u) := by
  ext σ
  rw [move_apply, coboundary_apply, coboundary_apply]
  rfl

/-- Restriction on the actual image of the coboundary. -/
def state (h : X ≤ Y) (n : ℕ) :
    CoboundaryGroup (G := G) Y n →+ CoboundaryGroup (G := G) X n :=
  ((move h (n + 1)).comp (coboundary (G := G) Y n).range.subtype.toAddMonoidHom).codRestrict
    (coboundary (G := G) X n).range (by
      rintro ⟨_,u,rfl⟩
      exact ⟨move h n u, (move_coboundary h u).symm⟩)

@[simp] theorem state_apply (h : X ≤ Y) (A : CoboundaryGroup (G := G) Y n)
    (σ : Simplex X (n+1)) : (state h n A).val σ = A.val (incl h σ) := rfl

theorem state_square (h : X ≤ Y) (u : Cochain Y n G) :
    state h n (coboundaryToRange Y n u) = coboundaryToRange X n (move h n u) :=
  Subtype.ext (move_coboundary h u)

abbrev Chain (K : AbstractSimplicialComplex V) (n : ℕ) := Simplex K n →₀ ℤ

def basis (K : AbstractSimplicialComplex V) (n : ℕ) : Cochain K n (Chain K n) :=
  Finsupp.equivFunOnFinite.symm fun σ => Finsupp.single σ 1

omit [LinearOrder V] in
@[simp] theorem basis_apply (σ : Simplex X n) :
    basis X n σ = Finsupp.single σ 1 := rfl

/-- On a generator, delete one vertex at a time with the same incidence
signs as for ordinary cochains. -/
def boundary (K : AbstractSimplicialComplex V) (n : ℕ) :
    Chain K (n + 1) →ₗ[ℤ] Chain K n :=
  Finsupp.linearCombination ℤ (fun σ => coboundary K n (basis K n) σ)

@[simp] theorem boundary_single (σ : Simplex X (n+1)) :
    boundary X n (Finsupp.single σ 1) = coboundary X n (basis X n) σ := by
  rw [boundary, Finsupp.linearCombination_single, one_smul]

def augmentation (K : AbstractSimplicialComplex V) : Chain K 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

def ReducedCycle (K : AbstractSimplicialComplex V) : (n : ℕ) → Chain K n → Prop
  | 0, z => augmentation K z = 0
  | n+1, z => boundary K n z = 0

def Supported (D : Set (Finset V)) (z : Chain X n) : Prop :=
  ∀ σ, σ.val ∉ D → z σ = 0

/-- The integral acyclicity hypothesis is required only for new simplices,
and only in the degree of their boundaries. -/
structure Carrier (X Y : AbstractSimplicialComplex V) where
  region : Face Y → Set (Finset V)
  inside : ∀ {σ a}, a ∈ region σ → a ∈ X
  lower : ∀ {σ a b}, a ∈ region σ → b ⊆ a → b.Nonempty → b ∈ region σ
  mono : ∀ {σ τ : Face Y}, σ.val ⊆ τ.val → region σ ⊆ region τ
  contains : ∀ {σ : Face Y}, σ.val ∈ X → σ.val ∈ region σ
  fill : ∀ (n : ℕ) (τ : Simplex Y (n+1)), τ.val ∉ X →
    ∀ z : Chain X n, Supported (region (face τ)) z → ReducedCycle X n z →
      ∃ w : Chain X (n+1), Supported (region (face τ)) w ∧ boundary X n w = z

/-- Change of coefficient group commutes with the alternating sum of faces. -/
theorem coeff_map (f : G →ₗ[ℤ] H) (u : Cochain Y n G) (v : Cochain Y n H)
    (h : ∀ σ, f (u σ) = v σ) (τ : Simplex Y (n+1)) :
    f (coboundary Y n u τ) = coboundary Y n v τ := by
  rw [coboundary_apply, coboundary_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, h]

theorem boundary_squared (z : Chain X (n+1+1)) :
    boundary X n (boundary X (n+1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ k =>
    have hp : ∀ η, boundary X n (basis X (n+1) η) = coboundary X n (basis X n) η :=
      fun η => boundary_single η
    have h := coeff_map (boundary X n) (basis X (n+1)) (coboundary X n (basis X n)) hp σ
    rw [coboundary_coboundary] at h
    have h' : boundary X (n+1) (Finsupp.single σ k) =
        k • coboundary X (n+1) (basis X (n+1)) σ := by rw [boundary, Finsupp.linearCombination_single]
    rw [h', map_smul, h, Finsupp.zero_apply, smul_zero]

namespace Carrier
variable (C : Carrier X Y)

/-- A degree of the retraction, with a proof that the image of each
next boundary is a reduced cycle. -/
structure Stage (C : Carrier X Y) (n : ℕ) where
  row : Cochain Y n (Chain X n)
  fixed : ∀ (τ : Simplex Y n) (hx : τ.val ∈ X),
    row τ = Finsupp.single (⟨τ.val, hx, τ.property.2⟩ : Simplex X n) 1
  supported : ∀ τ, Supported (C.region (face τ)) (row τ)
  cycle : ∀ τ, ReducedCycle X n (coboundary Y n row τ)

omit [LinearOrder V] [Fintype V] in
theorem old_vertex (X : AbstractSimplicialComplex V) (τ : Simplex Y 0) : τ.val ∈ X := by
  have hc : τ.val.card = 1 := τ.property.2
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
  rw [hx]
  exact X.singleton_mem x

def oldSimplex (τ : Simplex Y n) (h : τ.val ∈ X) : Simplex X n :=
  ⟨τ.val, h, τ.property.2⟩

theorem supported_old (τ : Simplex Y n) (h : τ.val ∈ X) :
    Supported (C.region (face τ)) (Finsupp.single (oldSimplex τ h) 1) := by
  classical
  intro σ hs
  have hn : oldSimplex τ h ≠ σ := by
    intro he
    subst σ
    exact hs (C.contains h)
  simp [hn]

def start : Stage C 0 := by
  let r : Cochain Y 0 (Chain X 0) :=
    Finsupp.equivFunOnFinite.symm fun τ => Finsupp.single (oldSimplex τ (old_vertex X τ)) 1
  refine ⟨r, fun _ _ => rfl, fun τ => C.supported_old τ (old_vertex X τ), ?_⟩
  intro τ
  change augmentation X (coboundary Y 0 r τ) = 0
  have he : ∀ σ, augmentation X (r σ) = constantCochain Y (1 : ℤ) σ := by
    intro σ
    change augmentation X (Finsupp.single (oldSimplex σ (old_vertex X σ)) 1) = (1 : ℤ)
    rw [augmentation, Finsupp.linearCombination_single, one_smul]
  rw [coeff_map _ _ _ he, coboundary_constantCochain, Finsupp.zero_apply]

theorem supported_cycle (p : Stage C n) (τ : Simplex Y (n+1)) :
    Supported (C.region (face τ)) (coboundary Y n p.row τ) := by
  intro σ hs
  rw [coboundary_apply, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have sub : (face (eraseVertex Y τ i.val i.property)).val ⊆ (face τ).val :=
    Finset.erase_subset _ _
  have hni : σ.val ∉ C.region (face (eraseVertex Y τ i.val i.property)) :=
    fun he => hs (C.mono sub he)
  rw [Finsupp.smul_apply, p.supported _ _ hni, smul_zero]

/-- On old simplices take the original basis vector. On new ones choose
a chain filling in the assigned subcomplex. -/
theorem next_exists (p : Stage C n) (τ : Simplex Y (n+1)) :
    ∃ z : Chain X (n+1), Supported (C.region (face τ)) z ∧
      boundary X n z = coboundary Y n p.row τ ∧
      ∀ hx : τ.val ∈ X, z = Finsupp.single (oldSimplex τ hx) 1 := by
  by_cases hx : τ.val ∈ X
  · refine ⟨_, C.supported_old τ hx, ?_, fun _ => rfl⟩
    rw [boundary_single, coboundary_apply, coboundary_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hx' : (eraseVertex Y τ i.val i.property).val ∈ X :=
      (eraseVertex X (oldSimplex τ hx) i.val i.property).property.1
    rw [p.fixed _ hx']
    rfl
  · obtain ⟨z,hz,hb⟩ := C.fill n τ hx _ (C.supported_cycle p τ) (p.cycle τ)
    exact ⟨z,hz,hb,fun h => (hx h).elim⟩

def step (p : Stage C n) : Stage C (n+1) := by
  let r : Cochain Y (n+1) (Chain X (n+1)) :=
    Finsupp.equivFunOnFinite.symm fun τ => (C.next_exists p τ).choose
  have h : ∀ τ, boundary X n (r τ) = coboundary Y n p.row τ :=
    fun τ => (C.next_exists p τ).choose_spec.2.1
  refine ⟨r, fun τ => (C.next_exists p τ).choose_spec.2.2,
    fun τ => (C.next_exists p τ).choose_spec.1, ?_⟩
  intro τ
  change boundary X n (coboundary Y (n+1) r τ) = 0
  rw [coeff_map _ _ _ h, coboundary_coboundary, Finsupp.zero_apply]

def stage (k : ℕ) : Stage C k :=
  Nat.rec (motive := fun n => Stage C n) C.start (fun _ p => C.step p) k

theorem stage_boundary (τ : Simplex Y (n+1)) :
    boundary X n ((C.stage (n+1)).row τ) = coboundary Y n (C.stage n).row τ :=
  (C.next_exists (C.stage n) τ).choose_spec.2.1


/-- The integral chain projection itself, assembled by linearity from its rows. -/
def project (n : ℕ) : Chain Y n →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ (fun τ => (C.stage n).row τ)

@[simp] theorem project_single (τ : Simplex Y n) (k : ℤ) :
    C.project n (Finsupp.single τ k) = k • (C.stage n).row τ := by
  rw [project, Finsupp.linearCombination_single]

theorem project_fixed (h : X ≤ Y) (σ : Simplex X n) :
    C.project n (Finsupp.single (incl h σ) 1) = Finsupp.single σ 1 := by
  rw [project_single, one_smul, (C.stage n).fixed _ σ.property.1]
  rfl

theorem project_boundary (z : Chain Y (n+1)) :
    boundary X n (C.project (n+1) z) = C.project n (boundary Y n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single τ k =>
    have h : ∀ σ, C.project n (basis Y n σ) = (C.stage n).row σ := by
      intro σ
      rw [basis_apply, C.project_single, one_smul]
    have hb : boundary Y n (Finsupp.single τ k) = k • coboundary Y n (basis Y n) τ := by
      rw [boundary, Finsupp.linearCombination_single]
    rw [C.project_single, map_smul, C.stage_boundary, hb, map_smul, coeff_map _ _ _ h]

end Carrier

/-- Evaluation of a cochain with arbitrary abelian coefficients on integral chains. -/
def pair (u : Cochain X n G) : Chain X n →ₗ[ℤ] G :=
  Finsupp.linearCombination ℤ (fun σ => u σ)

omit [LinearOrder V] [Fintype V] in
@[simp] theorem pair_single (u : Cochain X n G) (σ : Simplex X n) :
    pair u (Finsupp.single σ 1) = u σ := by
  rw [pair, Finsupp.linearCombination_single, one_smul]

theorem pair_boundary (u : Cochain X n G) (z : Chain X (n+1)) :
    pair u (boundary X n z) = pair (coboundary X n u) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single σ k =>
    have he : ∀ η, pair u (basis X n η) = u η := fun η => pair_single u η
    have hb : boundary X n (Finsupp.single σ k) = k • coboundary X n (basis X n) σ := by
      rw [boundary, Finsupp.linearCombination_single]
    rw [hb, map_smul, coeff_map _ _ _ he]
    rw [pair, Finsupp.linearCombination_single]

omit [LinearOrder V] [Fintype V] in
theorem pair_local (u v : Cochain X n G) {D : Set (Finset V)} {z : Chain X n}
    (hs : Supported D z) (he : ∀ σ : Simplex X n, σ.val ∈ D → u σ = v σ) :
    pair u z = pair v z := by
  simp only [pair, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [he σ (by by_contra h; exact Finsupp.mem_support_iff.mp hσ (hs σ h))]

variable (C : Carrier X Y)

/-- Extension is dual to the chain projection. It is additive even for
non-free coefficient groups. -/
def extendMove (n : ℕ) : Cochain X n G →+ Cochain Y n G where
  toFun u := Finsupp.equivFunOnFinite.symm fun σ => pair u ((C.stage n).row σ)
  map_zero' := by
    ext σ
    change pair (0 : Cochain X n G) ((C.stage n).row σ) = 0
    simp [pair, Finsupp.linearCombination_apply]
  map_add' u v := by
    ext σ
    change pair (u+v) ((C.stage n).row σ) =
      pair u ((C.stage n).row σ) + pair v ((C.stage n).row σ)
    simp [pair, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]

@[simp] theorem extendMove_apply (u : Cochain X n G) (τ : Simplex Y n) :
    extendMove C n u τ = pair u ((C.stage n).row τ) := rfl

theorem extendMove_coboundary (u : Cochain X n G) :
    extendMove C (n+1) (coboundary X n u) = coboundary Y n (extendMove C n u) := by
  ext τ
  rw [extendMove_apply, ← pair_boundary, C.stage_boundary]
  exact coeff_map (pair u) (C.stage n).row (extendMove C n u) (fun _ => rfl) τ

def extendState (n : ℕ) :
    CoboundaryGroup (G := G) X n →+ CoboundaryGroup (G := G) Y n :=
  ((extendMove C (n+1)).comp (coboundary (G := G) X n).range.subtype.toAddMonoidHom).codRestrict
    (coboundary (G := G) Y n).range (by
      rintro ⟨_,u,rfl⟩
      exact ⟨extendMove C n u, (extendMove_coboundary C u).symm⟩)

@[simp] theorem extendState_val (A : CoboundaryGroup (G := G) X n) :
    (extendState C n A).val = extendMove C (n+1) A.val := rfl

theorem extend_square (u : Cochain X n G) :
    extendState C n (coboundaryToRange X n u) = coboundaryToRange Y n (extendMove C n u) :=
  Subtype.ext (extendMove_coboundary C u)

theorem move_right_inverse (h : X ≤ Y) (u : Cochain X n G) :
    move h n (extendMove C n u) = u := by
  ext σ
  rw [move_apply, extendMove_apply, (C.stage n).fixed _ σ.property.1, pair_single]
  rfl

theorem state_right_inverse (h : X ≤ Y) (A : CoboundaryGroup (G := G) X n) :
    state h n (extendState C n A) = A :=
  Subtype.ext (move_right_inverse C h A.val)

theorem extendMove_local (τ : Simplex Y n) {u v : Cochain X n G}
    (he : ∀ σ : Simplex X n, σ.val ∈ C.region (face τ) → u σ = v σ) :
    extendMove C n u τ = extendMove C n v τ :=
  pair_local u v ((C.stage n).supported τ) he

theorem extendState_local (τ : Simplex Y (n+1)) {A B : CoboundaryGroup (G := G) X n}
    (he : ∀ σ : Simplex X (n+1), σ.val ∈ C.region (face τ) → A.val σ = B.val σ) :
    (extendState C n A).val τ = (extendState C n B).val τ :=
  extendMove_local C τ he

#print axioms Carrier.project_boundary
#print axioms Carrier.project_fixed
#print axioms state_square
#print axioms extend_square
#print axioms move_right_inverse
#print axioms state_right_inverse
#print axioms extendMove_local
#print axioms extendState_local

end Braiding.Extension
