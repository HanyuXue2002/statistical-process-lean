import Braiding.LinkRelative
import Braiding.LinkSimplex
import Formalization.SimplicialDegreeZero
import Formalization.SimplicialCoboundarySquare

/-!
# Exactness relative to a marked region

The marked region needs vanishing one degree lower than the ambient
complex. A closed supported cochain first has an ordinary supported
primitive. On each marked link that primitive restricts to an augmented
cocycle. Lift a link primitive back to the ambient complex and subtract
its coboundary. At degree zero this correction is a global constant.
-/
noncomputable section
namespace Braiding.Link
open GeneralSphereT.SimplicialCochain

variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {I t : Finset V} {D : Set (Finset V)} {r p n : ℕ}

/-- The reduced link condition for a marked region. Only faces in both
the region and the ambient complex enter the differential equations. -/
def MarkedVanishing (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q]
    (D : Set (Finset V)) (p : ℕ) : Prop :=
  ∀ (I : Finset V) (k : ℕ), I.card + k ≤ p → ∀ f : Finset V → Q,
    (∀ t, inLink X I t → I ∪ t ∈ D → t.card = k+1 → delta f t = 0) →
    ∃ g : Finset V → Q, ∀ t, inLink X I t → I ∪ t ∈ D → t.card = k → delta g t = f t

/-- Augmented coboundaries restrict to ordinary cocycles in all degrees. -/
theorem closed_delta (X : AbstractSimplicialComplex V) (r : ℕ) (f : Finset V → Q) :
    coboundary X r (fromTable X r (delta f)) = 0 := by
  cases r with
  | zero =>
    have he : fromTable X 0 (delta f) = constantCochain X (f ∅) := by
      apply Finsupp.ext
      intro σ
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.property.2
      change delta f σ.val = f ∅
      rw [hx]
      have h : ({x} : Finset V).filter (fun y => y < x) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun y hy => by
          rw [Finset.mem_singleton.mp hy]
          exact lt_irrefl x
      simp [delta, sign, h]
    rw [he, coboundary_constantCochain]
  | succ n =>
    have he : fromTable X (n+1) (delta f) = coboundary X n (fromTable X n f) :=
      Finsupp.ext fun σ => (differential f σ).symm
    rw [he, coboundary_coboundary]

/-- Local version of the orientation-twisted restriction to the link. -/
theorem read_closed_on (w : Cochain X r Q)
    (hs : ∀ σ : Simplex X r, ¬ I ⊆ σ.val → w σ = 0)
    (hz : ∀ σ : Simplex X (r+1), σ.val ∈ D → coboundary X r w σ = 0)
    (ht : inLink X I t) (hd : I ∪ t ∈ D) (hcard : I.card + t.card = r+2) :
    delta (read I (toTable w)) t = 0 := by
  classical
  have support : ∀ s, ¬ I ⊆ s → toTable w s = 0 := by
    intro s hn
    unfold toTable
    split
    · next h => exact hs ⟨s,h⟩ hn
    · rfl
  let σ : Simplex X (r+1) := ⟨I ∪ t, ht.2, (Finset.card_union_of_disjoint ht.1).trans hcard⟩
  have he := differential (toTable w) σ
  rw [from_to, hz σ hd] at he
  have h := delta_union (read I (toTable w)) ht.1
  rw [lift_read support, ← show (0 : Q) = delta (toTable w) (I ∪ t) from he] at h
  rw [← one_smul ℤ (delta (read I (toTable w)) t), ← twist_sq I t, mul_smul, ← h, smul_zero]

theorem relative_exact (h : SupportedExact X Q p) (hm : MarkedVanishing X Q D p) :
    RelativeExact X Q D p := by
  intro I r hr z hs hz
  obtain ⟨w, hw, dw⟩ := h I r hr z (fun σ hn => hs σ (Or.inl hn)) hz
  by_cases hle : I.card ≤ r+1
  · let k := r+1-I.card
    have hk : I.card + k = r+1 := Nat.add_sub_of_le hle
    have hzero : ∀ σ : Simplex X (r+1), σ.val ∈ D → coboundary X r w σ = 0 := by
      intro σ hd
      rw [dw]
      exact hs σ (Or.inr hd)
    obtain ⟨g, hg⟩ := hm I k (by omega) (read I (toTable w))
      (fun _ ht hd hcard => read_closed_on w hw hzero ht hd (by omega))
    refine ⟨w - fromTable X r (delta (lift I g)), ?_, ?_⟩
    · intro τ hτ
      change w τ - delta (lift I g) τ.val = 0
      apply sub_eq_zero.mpr
      by_cases hin : I ⊆ τ.val
      · let t := τ.val \ I
        have hu : I ∪ t = τ.val :=
          (Finset.union_comm _ _).trans (Finset.sdiff_union_of_subset hin)
        have ht : inLink X I t := ⟨Finset.sdiff_disjoint.symm, by rw [hu]; exact τ.property.1⟩
        have hd : I ∪ t ∈ D := by rw [hu]; exact hτ.resolve_left (not_not.mpr hin)
        have hct : t.card = k := by
          rw [show t = τ.val \ I from rfl, Finset.card_sdiff_of_subset hin, τ.property.2]
        symm
        calc
          _ = delta (lift I g) (I ∪ t) := congrArg _ hu.symm
          _ = twist I t • delta g t := delta_union _ ht.1
          _ = twist I t • read I (toTable w) t := by rw [hg _ ht hd hct]
          _ = w τ := by rw [read, hu, toTable_apply, smul_smul, twist_sq, one_smul]
      · rw [delta_off _ hin, hw τ hin]
    · rw [map_sub, closed_delta, sub_zero, dw]
  · refine ⟨w, ?_, dw⟩
    intro τ _
    exact hw τ fun hi => hle ((Finset.card_le_card hi).trans_eq τ.property.2)

omit [Fintype V] in
/-- Every marked simplex of dimension at least p satisfies the required
relative hypothesis, including when its dimension is exactly p. -/
theorem marked_of_simplex (σ : Simplex X n) (hp : p ≤ n) :
    MarkedVanishing X Q {τ | τ ⊆ σ.val} p := by
  intro I k hk f hf
  let s := σ.val \ I
  have hs : s.Nonempty := Finset.sdiff_nonempty_of_card_lt_card (by rw [σ.property.2]; omega)
  let a := s.min' hs
  have ha : a ∈ σ.val ∧ a ∉ I := Finset.mem_sdiff.mp (s.min'_mem hs)
  refine ⟨cone a f, ?_⟩
  intro t ht hd hcard
  change I ∪ t ⊆ σ.val at hd
  have hsub : t ⊆ σ.val := Finset.subset_union_right.trans hd
  have hmin : ∀ x ∈ t, a ≤ x := fun x hx =>
    s.min'_le x (Finset.mem_sdiff.mpr ⟨hsub hx, fun h => Finset.disjoint_left.mp ht.1 h hx⟩)
  by_cases hin : a ∈ t
  · exact cone_inside f hmin hin
  have hsub' : I ∪ insert a t ⊆ σ.val :=
    Finset.union_subset (Finset.subset_union_left.trans hd) (Finset.insert_subset ha.1 hsub)
  have hc : inLink X I (insert a t) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hi hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ha.2 hi
      · exact Finset.disjoint_left.mp ht.1 hi h
    · exact (X.isRelLowerSet_faces σ.property.1).2 hsub'
        ((Finset.insert_nonempty _ _).mono Finset.subset_union_right)
  have he := hf _ hc hsub' (by rw [Finset.card_insert_of_notMem hin, hcard])
  rw [cone_outside f hmin hin] at he
  exact (sub_eq_zero.mp he).symm

theorem relative_exact_of_simplex (h : SupportedExact X Q p) (σ : Simplex X n) (hp : p ≤ n) :
    RelativeExact X Q {τ | τ ⊆ σ.val} p :=
  relative_exact h (marked_of_simplex σ hp)

theorem relative_exact_of_face (h : SupportedExact X Q p) (σ : Simplex X p) :
    RelativeExact X Q {τ | τ ⊆ σ.val} p :=
  relative_exact_of_simplex h σ le_rfl

#print axioms relative_exact_of_face

end Braiding.Link
