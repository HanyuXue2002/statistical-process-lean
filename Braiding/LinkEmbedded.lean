import Braiding.LinkMarked
import Braiding.LinkGeometry

/-!
# Embedded marked subcomplexes

The marked vertices may form a strict subset of the ambient vertices.
An order embedding transports link cochains and preserves all incidence
signs. Thus the marked link hypothesis follows from reduced vanishing
on the marked complex with its own vertex set.
-/
noncomputable section
namespace Braiding.Link

variable {V W Q : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable [AddCommGroup Q] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable {D : Set (Finset V)} {p d : ℕ}

def Marks (X : AbstractSimplicialComplex V) (D : Set (Finset V))
    (Y : AbstractSimplicialComplex W) (e : W ↪o V) : Prop :=
  ∀ s, s ∈ X ∧ s ∈ D ↔ ∃ t ∈ Y, t.map e.toEmbedding = s

omit [Fintype W] [Fintype V] in
theorem delta_map (e : W ↪o V) (f : Finset V → Q) (s : Finset W) :
    delta f (s.map e.toEmbedding) = delta (fun t => f (t.map e.toEmbedding)) s := by
  unfold delta
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  unfold sign
  have he : s.filter ((fun v => v < e.toEmbedding x) ∘ e.toEmbedding) =
      s.filter (fun y => y < x) := Finset.filter_congr fun _ _ => e.lt_iff_lt
  rw [← Finset.map_erase, Finset.filter_map, Finset.card_map, he]

omit [Fintype V] [Fintype W] [LinearOrder W] in
theorem subset_map {e : W ↪ V} {u : Finset V} {s : Finset W} (h : u ⊆ s.map e) :
    ∃ t : Finset W, t ⊆ s ∧ t.map e = u := by
  refine ⟨s.filter (fun w => e w ∈ u), Finset.filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hw).2
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (h hx)
    exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hx⟩, rfl⟩

omit [Fintype V] [Fintype W] in
theorem marked_of_embedding {e : W ↪o V} (hm : Marks X D Y e)
    (hv : LinkVanishing Y Q d) (hp : p ≤ d) : MarkedVanishing X Q D p := by
  intro I k hk f hf
  by_cases existsFace : ∃ s, inLink X I s ∧ I ∪ s ∈ D
  · obtain ⟨s, hs, hd⟩ := existsFace
    obtain ⟨u, hu, he⟩ := (hm _).mp ⟨hs.2, hd⟩
    have hI : I ⊆ u.map e.toEmbedding := by rw [he]; exact Finset.subset_union_left
    obtain ⟨i, hi, rfl⟩ := subset_map hI
    have hface : i = ∅ ∨ i ∈ Y := i.eq_empty_or_nonempty.imp_right fun hn =>
      (Y.isRelLowerSet_faces hu).2 hi hn
    rw [Finset.card_map] at hk
    have closed : ∀ t, inLink Y i t → t.card = k+1 →
        delta (fun t => f (t.map e.toEmbedding)) t = 0 := by
      intro t ht hcard
      have hm' := (hm _).mpr ⟨i ∪ t, ht.2, rfl⟩
      rw [Finset.map_union] at hm'
      rw [← delta_map e f]
      exact hf _ ⟨(Finset.disjoint_map _).mpr ht.1, hm'.1⟩ hm'.2 ((Finset.card_map _).trans hcard)
    obtain ⟨g, hg⟩ := hv i hface k (hk.trans hp) _ closed
    let G := Function.extend (Finset.map e.toEmbedding) g (fun _ => 0)
    have hG : (fun t => G (t.map e.toEmbedding)) = g :=
      funext ((Finset.map_injective e.toEmbedding).extend_apply g (fun _ => 0))
    refine ⟨G, ?_⟩
    intro v hv hdv hcard
    obtain ⟨w, hw, hew⟩ := (hm _).mp ⟨hv.2, hdv⟩
    have hh : v ⊆ w.map e.toEmbedding := by rw [hew]; exact Finset.subset_union_right
    obtain ⟨t, _, rfl⟩ := subset_map hh
    rw [← Finset.map_union] at hew
    have ht : inLink Y i t :=
      ⟨(Finset.disjoint_map _).mp hv.1, by rw [← Finset.map_injective _ hew]; exact hw⟩
    rw [delta_map, hG]
    exact hg _ ht ((Finset.card_map _).symm.trans hcard)
  · refine ⟨fun _ => 0, ?_⟩
    exact fun s hs hd _ => (existsFace ⟨s, hs, hd⟩).elim

theorem relative_exact_of_embedding {e : W ↪o V} (h : SupportedExact X Q p)
    (hm : Marks X D Y e) (hv : ReducedLinks Y Q d) (hp : p ≤ d) : RelativeExact X Q D p :=
  relative_exact h (marked_of_embedding hm (vanishing_of_reduced hv) hp)

#print axioms relative_exact_of_embedding

end Braiding.Link
