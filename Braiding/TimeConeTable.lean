import Braiding.TimeCone
import Braiding.TimeTable
import Formalization.SimplicialFacetData

/-! Local time primitives can be chosen independently on every spatial
simplex. Each chosen cone acts on *global* labels, so the proof never
extends a function table from a chosen list of local configurations. -/
noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain
variable {V : Type} [LinearOrder V] [Fintype V]
variable {C : Complex} (R : View C V) (X : AbstractSimplicialComplex V)

theorem timeExact (Q : Type) [AddCommGroup Q]
    (h : ∀ σ : NonemptySimplex X, ∃ H : Homotopy C, H.Local (fun k => R.sees k σ.val)) :
    (R.tables X Q).TimeExact := by
  intro r s f hf
  let H (σ : Simplex X r) := (h ⟨σ.val,σ.property.1⟩).choose
  have loc (σ : Simplex X r) : (H σ).Local (fun k => R.sees k σ.val) :=
    (h ⟨σ.val,σ.property.1⟩).choose_spec
  let g : Label C s → Cochain X r Q :=
    fun x => Finsupp.equivFunOnFinite.symm (fun σ => f.val ((H σ).cone x) σ)
  have hg (x : Label C s) (σ : Simplex X r) :
      g x σ = f.val ((H σ).cone x) σ := by simp [g]
  have legal : g ∈ R.localGroup X Q r s := by
    intro σ x y he
    rw [hg, hg]
    exact f.property σ _ _ ((loc σ).cone_local he)
  refine ⟨⟨g,legal⟩,?_⟩
  apply Subtype.ext
  funext x
  apply Finsupp.ext
  intro σ
  have closed (y : Label C (s+2)) :
      alt (fun i => f.val (y.face i) σ) = 0 := by
    have hy := congrArg (fun a : R.E X Q r (s+2) => a.val y σ) hf
    change alt (fun i => f.val (y.face i)) σ = 0 at hy
    simpa only [alt, Finsupp.finset_sum_apply, Finsupp.smul_apply] using hy
  have hx := (loc σ).primitive (fun y => f.val y σ) (f.property σ) closed x
  change alt (fun i => g (x.face i)) σ = f.val x σ
  simpa only [alt, Finsupp.finset_sum_apply, Finsupp.smul_apply, hg] using hx

end Braiding.Time.View
