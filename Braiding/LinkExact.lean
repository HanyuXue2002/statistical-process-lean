import Formalization.FiniteSimplicialCochain

/-! Exactness in the cochain subcomplex supported on the cofaces of a set. -/
namespace Braiding.Link
open GeneralSphereT.SimplicialCochain

variable {V : Type} [LinearOrder V] [Fintype V]

def SupportedExact (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q] (p : ℕ) : Prop :=
  ∀ (I : Finset V) (r : ℕ), r < p → ∀ z : Cochain X (r+1) Q,
    (∀ σ : Simplex X (r+1), ¬ I ⊆ σ.val → z σ = 0) →
    coboundary X (r+1) z = 0 →
      ∃ w : Cochain X r Q,
        (∀ τ : Simplex X r, ¬ I ⊆ τ.val → w τ = 0) ∧ coboundary X r w = z

end Braiding.Link
