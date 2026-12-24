import Braiding.LinkGeometry
import Braiding.LinkSimplex

/-! Input for the spatial augmentation in degree zero. -/
noncomputable section
namespace Braiding.Link
open GeneralSphereT.SimplicialCochain
variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {d : ℕ}

/-- On a nonempty complex, exactness at degree zero in the link of
the empty face is constancy of ordinary closed zero-cochains. -/
theorem constants_of_empty (h : ReducedLinkExact X Q ∅ 1) :
    ∀ f : Cochain X 0 Q, coboundary X 0 f = 0 → ∃ a, constantCochain X a = f := by
  intro f hf
  have closed : ∀ t, inLink X ∅ t → t.card = 1+1 → delta (toTable f) t = 0 := by
    intro t ht hcard
    let σ : Simplex X 1 := ⟨t, by simpa using ht.2, hcard⟩
    have he := differential (toTable f) σ
    rw [from_to, hf, Finsupp.zero_apply] at he
    exact he.symm
  obtain ⟨g, hg⟩ := h (toTable f) closed
  refine ⟨g ∅, ?_⟩
  apply Finsupp.ext
  intro σ
  have hs : inLink X ∅ σ.val := ⟨by simp, by simpa using σ.property.1⟩
  have he := hg _ hs σ.property.2
  rw [toTable_apply] at he
  have hd : delta g σ.val = g ∅ := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.property.2
    rw [hx, delta_singleton]
  exact hd.symm.trans he

theorem constants_of_links (h : LinkVanishing X Q d) (hd : 0 < d) :
    ∀ f : Cochain X 0 Q, coboundary X 0 f = 0 → ∃ a, constantCochain X a = f :=
  constants_of_empty (h ∅ (Or.inl rfl) 1 (by rw [Finset.card_empty]; omega))

theorem constants_of_simplex (h : Finset.univ ∈ X) (hv : 0 < Fintype.card V) :
    ∀ f : Cochain X 0 Q, coboundary X 0 f = 0 → ∃ a, constantCochain X a = f :=
  constants_of_empty (reduced_simplex h (by simpa using hv) 1)

theorem distinct_of_reduced (h : ReducedLinks X Q d) (hd : 0 < d) :
    ∃ a b : V, a ≠ b := by
  obtain ⟨a, _⟩ := h ∅ (Or.inl rfl) (by simp)
  obtain ⟨b, _⟩ := h {a.val} (Or.inr (X.singleton_mem _)) (by rw [Finset.card_singleton]; omega)
  exact ⟨b.val, a.val, by simpa using b.property.1⟩

#print axioms constants_of_links
#print axioms distinct_of_reduced

end Braiding.Link
