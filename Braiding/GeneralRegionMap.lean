import Braiding.Extension

/-!
# Acyclic carriers across different vertex sets

The rows are integral, including the degree-zero augmentation. This
construction makes no choice of coefficient group until the dual pullback.
-/
noncomputable section
namespace Braiding.Extension

open GeneralSphereT.SimplicialCochain
variable {V W G : Type} [LinearOrder V] [Fintype V]
  [LinearOrder W] [Fintype W] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W} {n : ℕ}

structure SupportMap (Y : AbstractSimplicialComplex W) (X : AbstractSimplicialComplex V) where
  region : Face Y → Set (Finset V)
  mono : ∀ {σ τ : Face Y}, σ.val ⊆ τ.val → region σ ⊆ region τ
  vertex : ∀ τ : Simplex Y 0, ∃ a : Simplex X 0, a.val ∈ region (face τ)
  fill : ∀ (n : ℕ) (τ : Simplex Y (n+1)) (z : Chain X n),
    Supported (region (face τ)) z → ReducedCycle X n z →
    ∃ w : Chain X (n+1), Supported (region (face τ)) w ∧ boundary X n w = z

namespace SupportMap
variable (C : SupportMap Y X)

structure Stage (C : SupportMap Y X) (n : ℕ) where
  row : Cochain Y n (Chain X n)
  supported : ∀ τ, Supported (C.region (face τ)) (row τ)
  cycle : ∀ τ, ReducedCycle X n (coboundary Y n row τ)

def start : Stage C 0 := by
  let r : Cochain Y 0 (Chain X 0) :=
    Finsupp.equivFunOnFinite.symm fun τ => Finsupp.single (C.vertex τ).choose 1
  refine ⟨r, ?_, ?_⟩
  · intro τ σ hn
    have ne : σ ≠ (C.vertex τ).choose := fun e => hn (e.symm ▸ (C.vertex τ).choose_spec)
    exact Finsupp.single_eq_of_ne ne
  intro τ
  change augmentation X (coboundary Y 0 r τ) = 0
  have he : ∀ σ, augmentation X (r σ) = constantCochain Y (1 : ℤ) σ := by
    intro σ
    change augmentation X (Finsupp.single (C.vertex σ).choose 1) = (1 : ℤ)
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

theorem next_exists (p : Stage C n) (τ : Simplex Y (n+1)) :
    ∃ z : Chain X (n+1), Supported (C.region (face τ)) z ∧
      boundary X n z = coboundary Y n p.row τ :=
  C.fill n τ _ (C.supported_cycle p τ) (p.cycle τ)

def step (p : Stage C n) : Stage C (n+1) := by
  let r : Cochain Y (n+1) (Chain X (n+1)) :=
    Finsupp.equivFunOnFinite.symm fun τ => (C.next_exists p τ).choose
  have h : ∀ τ, boundary X n (r τ) = coboundary Y n p.row τ :=
    fun τ => (C.next_exists p τ).choose_spec.2
  refine ⟨r, fun τ => (C.next_exists p τ).choose_spec.1, ?_⟩
  intro τ
  change boundary X n (coboundary Y (n+1) r τ) = 0
  rw [coeff_map _ _ _ h, coboundary_coboundary, Finsupp.zero_apply]

def stage (k : ℕ) : Stage C k :=
  Nat.rec (motive := fun n => Stage C n) C.start (fun _ p => C.step p) k

theorem stage_boundary (τ : Simplex Y (n+1)) :
    boundary X n ((C.stage (n+1)).row τ) = coboundary Y n (C.stage n).row τ :=
  (C.next_exists (C.stage n) τ).choose_spec.2


/-- The integral chain projection itself, assembled by linearity from its rows. -/
def project (n : ℕ) : Chain Y n →ₗ[ℤ] Chain X n :=
  Finsupp.linearCombination ℤ (fun τ => (C.stage n).row τ)

@[simp] theorem project_single (τ : Simplex Y n) (k : ℤ) :
    C.project n (Finsupp.single τ k) = k • (C.stage n).row τ := by
  rw [project, Finsupp.linearCombination_single]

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

theorem stage_augmentation (σ : Simplex Y 0) : augmentation X ((C.stage 0).row σ) = 1 := by
  change augmentation X (Finsupp.single (C.vertex σ).choose 1) = (1 : ℤ)
  rw [augmentation, Finsupp.linearCombination_single, one_smul]

theorem project_augmentation (z : Chain Y 0) :
    augmentation X (C.project 0 z) = augmentation Y z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single σ k =>
    rw [C.project_single,map_smul,C.stage_augmentation,augmentation,
      Finsupp.linearCombination_single]

theorem project_support {S : Set (Finset W)} {T : Set (Finset V)}
    {z : Chain Y n} (hs : Supported S z)
    (he : ∀ σ : Simplex Y n, σ.val ∈ S → C.region (face σ) ⊆ T) :
    Supported T (C.project n z) := by
  intro τ hτ
  simp only [project, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  have h : σ.val ∈ S := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hσ (hs σ hn)
  rw [(C.stage n).supported σ τ (fun a => hτ (he σ h a)), smul_zero]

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

theorem extendMove_local (τ : Simplex Y n) {u v : Cochain X n G}
    (he : ∀ σ : Simplex X n, σ.val ∈ C.region (face τ) → u σ = v σ) :
    extendMove C n u τ = extendMove C n v τ :=
  pair_local u v ((C.stage n).supported τ) he

theorem extendState_local (τ : Simplex Y (n+1)) {A B : CoboundaryGroup (G := G) X n}
    (he : ∀ σ : Simplex X (n+1), σ.val ∈ C.region (face τ) → A.val σ = B.val σ) :
    (extendState C n A).val τ = (extendState C n B).val τ :=
  extendMove_local C τ he

theorem pair_project (u : Cochain X n G) (z : Chain Y n) :
    pair u (C.project n z) = pair (C.extendMove n u) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single σ k =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,C.project_single,
      one_smul,pair_single,C.extendMove_apply]

end SupportMap
end Braiding.Extension
