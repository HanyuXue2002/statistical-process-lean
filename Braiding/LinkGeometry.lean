import Braiding.LinkSphere
import Formalization.Transport.SphereCohomologyVanishing

/-!
# Vanishing for geometric links

The vertex type of a link consists only of genuine link vertices. This
matters for reduced cohomology in degrees -1 and 0. We transport the old
library's reduced vanishing theorem across the order-preserving embedding
of that type into the ambient vertex set.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Braiding.Link
open OpenDisk GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport GeneralSphereT.Transport.Prism

variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {I t : Finset V} {n : ℕ}

def isVertex (X : AbstractSimplicialComplex V) (I : Finset V) (v : V) : Prop :=
  v ∉ I ∧ I ∪ {v} ∈ X

abbrev Vertex (X : AbstractSimplicialComplex V) (I : Finset V) := {v : V // isVertex X I v}

instance vertexFintype (X : AbstractSimplicialComplex V) (I : Finset V) :
    Fintype (Vertex X I) := Fintype.ofFinite _

def ambient (s : Finset (Vertex X I)) : Finset V :=
  s.map (Function.Embedding.subtype _)

/-- The ordinary, nonaugmented simplicial link. -/
def link (X : AbstractSimplicialComplex V) (I : Finset V) :
    AbstractSimplicialComplex (Vertex X I) where
  faces := {s | s.Nonempty ∧ I ∪ ambient s ∈ X}
  isRelLowerSet_faces := by
    rintro s ⟨hn, hs⟩
    refine ⟨hn, ?_⟩
    intro t hts ht
    refine ⟨ht, (X.isRelLowerSet_faces hs).2 ?_ ?_⟩
    · exact Finset.union_subset_union Finset.Subset.rfl (Finset.map_subset_map.mpr hts)
    · exact ht.map.mono Finset.subset_union_right
  singleton_mem := by
    intro v
    exact ⟨Finset.singleton_nonempty _, by simpa [ambient] using v.property.2⟩

omit [Fintype V] in
theorem ambient_inLink {s : Finset (Vertex X I)} (hs : s ∈ link X I) :
    inLink X I (ambient s) :=
  ⟨Finset.disjoint_left.mpr fun _ hi hx =>
    (Finset.property_of_mem_map_subtype s hx).1 hi, hs.2⟩

omit [Fintype V] in
theorem link_face (ht : inLink X I t) (hne : t.Nonempty) :
    ∃ s : Finset (Vertex X I), s ∈ link X I ∧ ambient s = t := by
  classical
  have hv : ∀ x ∈ t, isVertex X I x := by
    intro x hx
    refine ⟨fun hi => Finset.disjoint_left.mp ht.1 hi hx, (X.isRelLowerSet_faces ht.2).2 ?_ ?_⟩
    · exact Finset.union_subset_union Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hx)
    · exact (Finset.singleton_nonempty _).mono Finset.subset_union_right
  let s := t.subtype (isVertex X I)
  have he : ambient s = t := Finset.subtype_map_of_mem hv
  refine ⟨s, ⟨?_, by rw [he]; exact ht.2⟩, he⟩
  have hc : s.card = t.card := (Finset.card_map _).symm.trans (congrArg Finset.card he)
  exact Finset.card_pos.mp (hc.symm ▸ Finset.card_pos.mpr hne)

omit [Fintype V] in
theorem delta_ambient (f : Finset V → Q) (s : Finset (Vertex X I)) :
    delta f (ambient s) = delta (fun a => f (ambient a)) s := by
  unfold delta ambient
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.map_erase, sign, Finset.filter_map, Finset.card_map]
  rfl

def push (g : Finset (Vertex X I) → Q) (t : Finset V) : Q := by
  classical
  exact g (t.subtype (isVertex X I))

omit [Fintype V] [AddCommGroup Q] in
theorem push_ambient (g : Finset (Vertex X I) → Q) (s : Finset (Vertex X I)) :
    push g (ambient s) = g s := by
  classical
  apply congrArg g
  apply Finset.map_injective (Function.Embedding.subtype _)
  exact Finset.subtype_map_of_mem fun _ h => Finset.property_of_mem_map_subtype s h

theorem link_closed {f : Finset V → Q}
    (hf : ∀ t, inLink X I t → t.card = n+2 → delta f t = 0) :
    coboundary (link X I) n (fromTable _ n (fun s => f (ambient s))) = 0 := by
  apply Finsupp.ext
  intro σ
  rw [differential, ← delta_ambient]
  exact hf _ (ambient_inLink σ.property.1) ((Finset.card_map _).trans σ.property.2)

omit [Fintype V] in
theorem delta_singleton (f : Finset V → Q) (v : V) : delta f {v} = f ∅ := by
  have h : ({v} : Finset V).filter (fun y => y < v) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y hy => by
      rw [Finset.mem_singleton.mp hy]
      exact lt_irrefl v
  simp [delta, sign, h]

omit [Fintype V] in
theorem exact_empty (b : Vertex X I) : ReducedLinkExact X Q I 0 := by
  intro f hf
  refine ⟨fun _ => 0, ?_⟩
  intro t _ hk
  have h := hf {b.val} ⟨by simpa using b.property.1, b.property.2⟩ (by simp)
  rw [Finset.card_eq_zero.mp hk]
  rw [delta_singleton] at h
  simpa [delta] using h.symm

theorem constant_of_reduced (b : V)
    (h : ReducedCohomologyZeroAt (G:=Q) X b 0)
    (u : Cochain X 0 Q) (hu : coboundary X 0 u = 0) :
    ∃ a : Q, u = constantCochain X a := by
  let a := u (basepointSimplex X b)
  let z : BasedZeroCochain (G:=Q) X b :=
    ⟨u - constantCochain X a, by
      change u (basepointSimplex X b) - a = 0
      exact sub_self _⟩
  have hz : z ∈ LinearMap.ker (basedZeroCoboundary (G:=Q) X b) :=
    LinearMap.mem_ker.mpr ((coboundary_sub_constantCochain X u a).trans hu)
  rw [show LinearMap.ker (basedZeroCoboundary (G:=Q) X b) = ⊥ from h] at hz
  have he : u - constantCochain X a = 0 :=
    congrArg Subtype.val ((Submodule.mem_bot _).mp hz)
  exact ⟨a, sub_eq_zero.mp he⟩

/-- Closed zero-cochains on connected links are constant. -/
theorem exact_singleton (b : Vertex X I)
    (h : ReducedCohomologyZeroAt (G:=Q) (link X I) b 0) : ReducedLinkExact X Q I 1 := by
  intro f hf
  obtain ⟨a, hu⟩ := constant_of_reduced b h _ (link_closed (n:=0) hf)
  refine ⟨fun _ => a, ?_⟩
  intro t ht hk
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk
  let x' : Vertex X I := ⟨x, by simpa using ht.1, ht.2⟩
  have he := DFunLike.congr_fun hu (basepointSimplex (link X I) x')
  change f (ambient {x'}) = a at he
  rw [delta_singleton]
  simpa [ambient, x'] using he.symm

/-- Positive degrees use the ordinary kernel-range condition on the link. -/
theorem exact_positive (b : Vertex X I)
    (h : ReducedCohomologyZeroAt (G:=Q) (link X I) b (n+1)) :
    ReducedLinkExact X Q I (n+2) := by
  intro f hf
  let u := fromTable (link X I) (n+1) (fun s => f (ambient s))
  have hu : u ∈ LinearMap.range (coboundary (G:=Q) (link X I) n) := by
    rw [show LinearMap.range (coboundary (G:=Q) (link X I) n) =
        LinearMap.ker (coboundary (G:=Q) (link X I) (n+1)) from h]
    exact link_closed (n:=n+1) hf
  obtain ⟨w, hw⟩ := hu
  refine ⟨push (toTable w), ?_⟩
  intro t ht hk
  obtain ⟨s, hs, rfl⟩ := link_face ht (Finset.card_pos.mp (by omega))
  let σ : Simplex (link X I) (n+1) := ⟨s, hs, (Finset.card_map _).symm.trans hk⟩
  rw [delta_ambient, show (fun a => push (toTable w) (ambient a)) = toTable w from
    funext (push_ambient _)]
  have he := differential (toTable w) σ
  rw [from_to, hw] at he
  exact he.symm

/-- Link vertices exist also for a zero-dimensional link. Higher
vanishing is exactly the reduced cohomological condition from the library. -/
def ReducedLinks (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q] (d : ℕ) : Prop :=
  ∀ I : Finset V, (I = ∅ ∨ I ∈ X) → I.card ≤ d →
    ∃ b : Vertex X I, ∀ j : ℕ, j < d - I.card →
      ReducedCohomologyZeroAt (G:=Q) (link X I) b j

theorem vanishing_of_reduced {d : ℕ} (h : ReducedLinks X Q d) : LinkVanishing X Q d := by
  intro I hI k hk
  obtain ⟨b,hb⟩ := h I hI (by omega)
  match k with
  | 0 => exact exact_empty b
  | 1 => exact exact_singleton b (hb 0 (by omega))
  | n+2 => exact exact_positive b (hb (n+1) (by omega))

/-- The link of the empty set is included. For each eligible face it
suffices to give the integral relative fundamental class of its link. -/
def OrientedLinks (X : AbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ I : Finset V, (I = ∅ ∨ I ∈ X) → I.card ≤ d →
    Nonempty (Vertex X I) ∧
      ∃ (coeff : Simplex (link X I) (d-I.card) → ℤ)
        (hz : boundary (orientedFacets (link X I) (d-I.card) coeff) = 0),
        IsRelativeHomologySphere (link X I) (d-I.card) coeff hz

theorem reduced_of_orientation {d : ℕ} (h : OrientedLinks X d) : ReducedLinks X Q d := by
  intro I hI hi
  obtain ⟨⟨b⟩, coeff, hz, hs⟩ := h I hI hi
  exact ⟨b, reducedExact_of_orientation _ _ coeff hz hs b⟩

theorem supported_exact_of_orientation {d p : ℕ} (h : OrientedLinks X d) (hp : p < d) :
    SupportedExact X Q p :=
  supported_exact_of_links d (vanishing_of_reduced (reduced_of_orientation h)) hp

#print axioms supported_exact_of_orientation

end Braiding.Link
