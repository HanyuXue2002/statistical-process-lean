import Braiding.LinkExact

/-! Supported exactness relative to the faces of a marked region. -/
namespace Braiding.Link
open GeneralSphereT.SimplicialCochain

variable {V : Type} [LinearOrder V] [Fintype V]

def RelativeExact (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q]
    (D : Set (Finset V)) (p : ℕ) : Prop :=
  ∀ (I : Finset V) (r : ℕ), r < p → ∀ z : Cochain X (r+1) Q,
    (∀ σ : Simplex X (r+1), (¬ I ⊆ σ.val ∨ σ.val ∈ D) → z σ = 0) →
    coboundary X (r+1) z = 0 →
      ∃ w : Cochain X r Q,
        (∀ τ : Simplex X r, (¬ I ⊆ τ.val ∨ τ.val ∈ D) → w τ = 0) ∧ coboundary X r w = z

end Braiding.Link
