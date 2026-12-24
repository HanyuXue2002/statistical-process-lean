import Braiding.TimeAug
import Braiding.TimeConeTable

/-!
# Relative time tables for a marked spatial subcomplex

A mark is a downward-closed set of nonempty faces, possibly supported on
only a few of the ambient vertices. All labels remain ambient labels.
-/
noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain Descent

variable {V : Type} [LinearOrder V] [Fintype V] {C : Complex}
variable (R : View C V) (X : AbstractSimplicialComplex V)
variable (Q : Type) [AddCommGroup Q] (D : Set (Finset V))

def Down : Prop :=
  ∀ σ ∈ D, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ D

def markedGroup (r s : ℕ) : AddSubgroup (R.E X Q r s) where
  carrier := {f | ∀ σ : Simplex X r, σ.val ∈ D → ∀ x, f.val x σ = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg σ hσ x
    change f.val x σ + g.val x σ = 0
    rw [hf σ hσ x, hg σ hσ x, add_zero]
  neg_mem' := by
    intro f hf σ hσ x
    change -(f.val x σ) = 0
    rw [hf σ hσ x, neg_zero]

abbrev Marked (r s) := ↥(R.markedGroup X Q D r s)

def marked (down : Down D) : Tables (R.Marked X Q D) where
  h r s := (((R.tables X Q).h r s).comp (R.markedGroup X Q D r s).subtype).codRestrict _
    (fun f σ hσ x => by
      change coboundary X r (f.val.val x) σ = 0
      rw [coboundary_apply]
      apply Finset.sum_eq_zero
      intro v _
      let τ := eraseVertex X σ v.val v.property
      have hτ := down _ hσ τ.val (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by rw [τ.property.2]; omega))
      rw [f.property τ hτ x, smul_zero])
  v r s := (((R.tables X Q).v r s).comp (R.markedGroup X Q D r s).subtype).codRestrict _
    (fun f σ hσ x => by
      change alt (fun i => f.val.val (x.face i)) σ = 0
      simp only [alt,Finsupp.finsetSum_apply,Finsupp.smul_apply,f.property σ hσ,
        smul_zero,Finset.sum_const_zero])
  hh r s f := Subtype.ext ((R.tables X Q).hh r s f.val)
  vv r s f := Subtype.ext ((R.tables X Q).vv r s f.val)
  square r s f := Subtype.ext ((R.tables X Q).square r s f.val)

variable {R X Q D}

/-- A single marked vertex kills all constants on a connected space. -/
theorem marked_zero (down : Down D) (hD : ∃ a : V, ({a} : Finset V) ∈ D)
    (hc : Constants X Q) (s : ℕ) (f : R.Marked X Q D 0 s)
    (hf : (R.marked X Q D down).h 0 s f = 0) : f = 0 := by
  obtain ⟨a,ha⟩ := hD
  have h : (R.tables X Q).h 0 s f.val = 0 := congrArg Subtype.val hf
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨c,he⟩ := hc (f.val.val x) (congrFun (congrArg Subtype.val h) x)
  have h0 := f.property (vrt X a) ha x
  rw [← he] at h0
  apply Finsupp.ext
  intro τ
  change f.val.val x τ = 0
  rw [← he]
  exact h0

/-- Projection to the unmarked coordinates commutes with the time
differential. Hence any ambient primitive gives a marked one. -/
theorem marked_time (down : Down D) (ht : (R.tables X Q).TimeExact) :
    (R.marked X Q D down).TimeExact := by
  classical
  intro r s f hf
  have closed : (R.tables X Q).v r (s+1) f.val = 0 := congrArg Subtype.val hf
  obtain ⟨a,ha⟩ := ht r s f.val closed
  let g : Label C s → Cochain X r Q := fun x =>
    Finsupp.equivFunOnFinite.symm (fun σ => if σ.val ∈ D then 0 else a.val x σ)
  have hg (x) (σ : Simplex X r) : g x σ = if σ.val ∈ D then 0 else a.val x σ := by
    simp [g]
  have legal : g ∈ R.localGroup X Q r s := by
    intro σ x y h
    rw [hg, hg, a.property σ x y h]
  have zero : (⟨g,legal⟩ : R.E X Q r s) ∈ R.markedGroup X Q D r s := by
    intro σ hσ x
    exact (hg x σ).trans (ite_eq_left hσ)
  refine ⟨⟨⟨g,legal⟩,zero⟩,Subtype.ext (Subtype.ext ?_)⟩
  funext x
  apply Finsupp.ext
  intro σ
  change alt (fun i => g (x.face i)) σ = f.val.val x σ
  by_cases hσ : σ.val ∈ D
  · simp only [alt,Finsupp.finsetSum_apply,Finsupp.smul_apply,hg,ite_eq_left hσ,
      smul_zero,Finset.sum_const_zero,f.property σ hσ]
  · have he : alt (fun i => a.val (x.face i)) σ = f.val.val x σ :=
      congrArg (fun b : R.E X Q r (s+1) => b.val x σ) ha
    simpa only [alt,Finsupp.finsetSum_apply,Finsupp.smul_apply,hg,ite_eq_right hσ] using he

theorem marked_cones (down : Down D)
    (h : ∀ σ : NonemptySimplex X, ∃ H : Homotopy C, H.Local (fun k => R.sees k σ.val)) :
    (R.marked X Q D down).TimeExact :=
  marked_time down (R.timeExact X Q h)

namespace Cut
variable {s : ℕ} (K : R.Cut s)
variable (X Q D)

def markedResets (down : Down D) : Resets (R.marked X Q D down) s V where
  P r i := (((K.resets X Q).P r i).comp (R.markedGroup X Q D r s).subtype).codRestrict _
    (fun f σ hσ x => f.property σ hσ (K.keep (Finset.univ.erase i) x))
  commute r i j f := Subtype.ext ((K.resets X Q).commute r i j f.val)
  reset r i f := Subtype.ext ((K.resets X Q).reset r i f.val)
  space r i f := Subtype.ext ((K.resets X Q).space r i f.val)

end Cut
end Braiding.Time.View

#print axioms Braiding.Time.View.marked_cones
