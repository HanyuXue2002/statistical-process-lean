import Braiding.LinkEmbedded
import Braiding.LinkRealization
import Braiding.LinkAcyclic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Relative exactness for a marked combinatorial ball

An interior link is a sphere and a boundary link is contractible. The
argument only needs contractibility of the latter links. For a link of
dimension zero it needs just one vertex. The empty face accounts for the
marked region as a whole.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Link
open AlgebraicTopology GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism
variable {V W Q : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable [AddCommGroup Q] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable {D : Set (Finset V)} {p d : ℕ}

/-- A sufficient link condition for a combinatorial ball. -/
def BallLinks (Y : AbstractSimplicialComplex W) (d : ℕ) : Prop :=
  ∀ I : Finset W, (I = ∅ ∨ I ∈ Y) → I.card ≤ d →
    Nonempty (Vertex Y I) ∧ (I.card < d →
      ContractibleSpace (SSet.toTop.obj (orderedComplexSSet (link Y I))) ∨
        (I.Nonempty ∧ Triangulated (link Y I) (d - I.card)))

theorem BallLinks.reduced (h : BallLinks Y d) : ReducedLinks Y Q d := by
  intro I hi hk
  obtain ⟨⟨b⟩, ht⟩ := h I hi hk
  refine ⟨b, fun j hj => ?_⟩
  rcases ht (by omega) with hc | ⟨_, ⟨e⟩, hp, c, hc, unit⟩
  · exact reduced_of_contractible _ b j
  · have hs := fundamentalClass_of_triangulation _ _ e b (by omega) hp c hc unit
    exact reducedExact_of_orientation _ _ c hc hs b j hj

/-- The marked simplex set, with its own vertices embedded in the ambient order. -/
def imageFaces (Y : AbstractSimplicialComplex W) (e : W ↪o V) : Set (Finset V) :=
  {s | ∃ t ∈ Y, t.map e.toEmbedding = s}

omit [Fintype V] [Fintype W] in
theorem image_down (Y : AbstractSimplicialComplex W) (e : W ↪o V) :
    ∀ σ ∈ imageFaces Y e, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ imageFaces Y e := by
  rintro _ ⟨t, ht, rfl⟩ τ hτ hne
  obtain ⟨u, hu, rfl⟩ := subset_map hτ
  exact ⟨u, (Y.isRelLowerSet_faces ht).2 hu (Finset.map_nonempty.mp hne), rfl⟩

omit [Fintype V] in
theorem BallLinks.image_vertex (h : BallLinks Y d) (e : W ↪o V) :
    ∃ a : V, ({a} : Finset V) ∈ imageFaces Y e := by
  obtain ⟨⟨b⟩, _⟩ := h ∅ (Or.inl rfl) (by simp)
  exact ⟨e b.val, {b.val}, Y.singleton_mem _, by simp⟩

omit [Fintype V] [Fintype W] in
theorem marks_image {e : W ↪o V} (hemb : ∀ t ∈ Y, t.map e.toEmbedding ∈ X) :
    Marks X (imageFaces Y e) Y e := by
  intro s
  refine ⟨fun h => h.2, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨hemb _ ht, t, ht, rfl⟩

theorem relative_exact_of_ball {e : W ↪o V} (h : SupportedExact X Q p)
    (hm : Marks X D Y e) (hb : BallLinks Y d) (hp : p ≤ d) : RelativeExact X Q D p :=
  relative_exact_of_embedding h hm hb.reduced hp

theorem relative_exact_ball_in_sphere (h : SphereLinks X d) (e : W ↪o V)
    (hemb : ∀ t ∈ Y, t.map e.toEmbedding ∈ X) (hb : BallLinks Y d) (hp : p < d) :
    RelativeExact X Q (imageFaces Y e) p :=
  relative_exact_of_ball (supported_exact_of_links d (vanishing_of_reduced h.reduced) hp)
    (marks_image hemb) hb hp.le

#print axioms relative_exact_ball_in_sphere

/-- In particular a homeomorphism to the closed unit ball supplies the
contractibility input for each boundary link, including the whole region. -/
theorem ball_links_of_realization
    (h : ∀ I : Finset W, (I = ∅ ∨ I ∈ Y) → I.card ≤ d →
      Nonempty (Vertex Y I) ∧ (I.card < d →
        Nonempty (SSet.toTop.obj (orderedComplexSSet (link Y I)) ≃ₜ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d-I.card))) 1) ∨
        (I.Nonempty ∧ Triangulated (link Y I) (d-I.card)))) : BallLinks Y d := by
  intro I hi hk
  obtain ⟨b, ht⟩ := h I hi hk
  refine ⟨b, fun hlt => ?_⟩
  rcases ht hlt with hhomeo | hσ
  · obtain ⟨homeo⟩ := hhomeo
    have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d-I.card))) 1) :=
      Metric.contractibleSpace_closedBall zero_le_one
    exact Or.inl homeo.contractibleSpace
  · exact Or.inr hσ

#print axioms ball_links_of_realization

end Braiding.Link
