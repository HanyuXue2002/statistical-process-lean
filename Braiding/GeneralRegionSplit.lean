import Braiding.GeneralRegionMap

/-! A composite carried by each original simplex is the identity on
chains, and hence has a strict splitting on partial translations. -/
noncomputable section
namespace Braiding.Extension.SupportMap
open GeneralSphereT.SimplicialCochain

variable {V W G : Type} [LinearOrder V] [Fintype V]
  [LinearOrder W] [Fintype W] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W} {n : ℕ}

variable (A : SupportMap X Y) (B : SupportMap Y X)

/-- There is just one possible top generator in the carrier of σ. -/
def Subordinate : Prop :=
  ∀ n (σ : Simplex X n) (τ : Simplex Y n),
    τ.val ∈ A.region (face σ) → ∀ s ∈ B.region (face τ), s ⊆ σ.val

theorem in_simplex (sub : A.Subordinate B) (σ : Simplex X n) :
    Supported {s | s ⊆ σ.val}
      (B.project n ((A.stage n).row σ) - Finsupp.single σ 1) := by
  have e : Supported {s | s ⊆ σ.val} (B.project n ((A.stage n).row σ)) :=
    B.project_support ((A.stage n).supported σ) (fun τ hτ _ hs => sub n σ τ hτ _ hs)
  intro ρ hρ
  have he : ρ ≠ σ := fun eq => hρ (eq.symm ▸ Finset.Subset.refl σ.val)
  rw [Finsupp.sub_apply,e ρ hρ,Finsupp.single_eq_of_ne he,sub_zero]

/-- The only required geometric input for this uniqueness statement is
that a reduced cycle carried by a simplex of its own dimension vanishes. -/
def Thin (X : AbstractSimplicialComplex V) : Prop :=
  ∀ k (σ : Simplex X k) (z : Chain X k), Supported {s | s ⊆ σ.val} z →
    ReducedCycle X k z → z = 0

theorem fixed_row (sub : A.Subordinate B) (thin : Thin X) (n : ℕ)
    (σ : Simplex X n) :
    B.project n ((A.stage n).row σ) = Finsupp.single σ 1 := by
  induction n with
  | zero =>
    apply sub_eq_zero.mp
    apply thin 0 σ _ (A.in_simplex B sub σ)
    change augmentation X _ = 0
    rw [map_sub,B.project_augmentation,A.stage_augmentation,augmentation,
      Finsupp.linearCombination_single,one_smul,sub_self]
  | succ n ih =>
    apply sub_eq_zero.mp
    apply thin (n+1) σ _ (A.in_simplex B sub σ)
    change boundary X n _ = 0
    rw [map_sub,B.project_boundary,A.stage_boundary,boundary_single]
    exact sub_eq_zero.mpr (coeff_map (B.project n) (A.stage n).row (basis X n) ih σ)

theorem split_project (sub : A.Subordinate B) (thin : Thin X) (z : Chain X n) :
    B.project n (A.project n z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | single σ k =>
    rw [A.project_single,map_smul,A.fixed_row B sub thin,Finsupp.smul_single_one]

theorem split_move (sub : A.Subordinate B) (thin : Thin X) (u : Cochain X n G) :
    A.extendMove n (B.extendMove n u) = u := by
  ext σ
  rw [A.extendMove_apply,← B.pair_project,A.fixed_row B sub thin,pair_single]

theorem split_state (sub : A.Subordinate B) (thin : Thin X)
    (u : CoboundaryGroup (G:=G) X n) :
    A.extendState n (B.extendState n u) = u :=
  Subtype.ext (A.split_move B sub thin u.val)

end Braiding.Extension.SupportMap
