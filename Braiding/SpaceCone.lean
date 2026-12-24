import Formalization.Section3SimplicialLocalTau
import Formalization.SimplicialDegreeZero

/-!
# Spatial cochain contractions modulo the observation on one face

The homotopy maps are defined on global cochains via the closed star.
For a subface of σ the cone formula only reads another subface of σ.
The identities on that simplex are therefore valid for arbitrary
extensions of the input cochains to the rest of the lattice.
-/

noncomputable section
namespace Braiding
open GeneralSphereT.SimplicialCochain

variable {V : Type} [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G]
variable (σ : NonemptySimplex X)

/-- The operators are global. All identities are tested on subfaces of σ. -/
structure SpaceCone where
  H : ∀ n, Cochain X (n+1) G →+ Cochain X n G
  E : Cochain X 0 G →+ G
  H_loc : ∀ n {f g : Cochain X (n+1) G}, (∀ a : Simplex X (n+1), a.val ⊆ σ.val → f a = g a) →
    ∀ a : Simplex X n, a.val ⊆ σ.val → H n f a = H n g a
  E_loc : ∀ {f g : Cochain X 0 G}, (∀ a : Simplex X 0, a.val ⊆ σ.val → f a = g a) → E f = E g
  constant : ∀ g, E (constantCochain X g) = g
  zero : ∀ f, ∀ a : Simplex X 0, a.val ⊆ σ.val →
    (constantCochain X (E f) + H 0 (coboundary X 0 f)) a = f a
  succ : ∀ n f, ∀ a : Simplex X (n+1), a.val ⊆ σ.val →
    (coboundary X n (H n f) + H (n+1) (coboundary X (n+1) f)) a = f a

namespace SpaceCone
variable (v : V) (hv : v ∈ σ.val)

private def homotopy (n : ℕ) : Cochain X (n+1) G →+ Cochain X n G :=
  (extendCarrierClosedStar X σ n).comp
    ((coneHomotopy X σ v hv n).toAddMonoidHom.comp
      (restrictClosedStar X σ (n+1)).toAddMonoidHom)

private def evaluation : Cochain X 0 G →+ G :=
  (closedStarAugmentation X σ v hv).toAddMonoidHom.comp
    (restrictClosedStar X σ 0).toAddMonoidHom

private theorem restriction (n : ℕ) (f : Cochain X (n+1) G) :
    restrictClosedStar X σ n (homotopy X G σ v hv n f) =
      coneHomotopy X σ v hv n (restrictClosedStar X σ (n+1) f) :=
  restrictClosedStar_extendCarrierClosedStar X σ n _

private theorem natural (n : ℕ) (f : Cochain X n G) :
    restrictClosedStar X σ (n+1) (coboundary X n f) =
      closedStarCoboundary X σ n (restrictClosedStar X σ n f) :=
  LinearMap.congr_fun (restrictClosedStar_coboundary X σ n) f

/-- One may choose any vertex of the observed face. -/
def atVertex : SpaceCone X G σ where
  H := homotopy X G σ v hv
  E := evaluation X G σ v hv
  H_loc := by
    intro n f g eq a ha
    let τ := faceInToClosedStar X σ σ Finset.Subset.rfl n ⟨a,ha⟩
    change restrictClosedStar X σ n (homotopy X G σ v hv n f) τ =
      restrictClosedStar X σ n (homotopy X G σ v hv n g) τ
    rw [restriction, restriction]
    by_cases h : v ∈ τ.val.val
    · rw [coneHomotopy_apply_of_mem _ _ _ _ _ _ _ h, coneHomotopy_apply_of_mem _ _ _ _ _ _ _ h]
    · rw [coneHomotopy_apply_of_not_mem _ _ _ _ _ _ _ h,
        coneHomotopy_apply_of_not_mem _ _ _ _ _ _ _ h, restrictClosedStar_apply, restrictClosedStar_apply]
      apply congrArg (_ • ·)
      apply eq
      exact Finset.insert_subset hv ha
  E_loc := by
    intro f g eq
    exact eq (closedStarApex X σ v hv).val (Finset.singleton_subset_iff.mpr hv)
  constant _ := rfl
  zero := by
    intro f a ha
    let τ := faceInToClosedStar X σ σ Finset.Subset.rfl 0 ⟨a,ha⟩
    have h := closedStar_contraction_zero X σ v hv (restrictClosedStar X σ 0 f)
    change (closedStarConstant X σ (evaluation X G σ v hv f) +
      restrictClosedStar X σ 0 (homotopy X G σ v hv 0 (coboundary X 0 f))) τ =
      restrictClosedStar X σ 0 f τ
    rw [restriction, natural, h]
    change (closedStarConstant X σ (evaluation X G σ v hv f) +
      (restrictClosedStar X σ 0 f - closedStarConstant X σ (evaluation X G σ v hv f))) τ = _
    rw [add_comm, sub_add_cancel]
  succ := by
    intro n f a ha
    let τ := faceInToClosedStar X σ σ Finset.Subset.rfl (n+1) ⟨a,ha⟩
    change (restrictClosedStar X σ (n+1) (coboundary X n (homotopy X G σ v hv n f)) +
      restrictClosedStar X σ (n+1) (homotopy X G σ v hv (n+1) (coboundary X (n+1) f))) τ =
      restrictClosedStar X σ (n+1) f τ
    rw [natural, restriction, restriction, natural, closedStar_contraction_positive]

/-- Canonical choice of the least vertex of σ. -/
def get : SpaceCone X G σ := atVertex X G σ (carrierApex X σ) (carrierApex_mem X σ)

end SpaceCone
end Braiding
