import Braiding.LinkSphere

/-!
# Exactness on a marked simplex

A proper face in a simplex has a simplex for its link. Contract the
augmented link complex by adjoining its least vertex. This includes the
empty face of the link and works over every abelian coefficient group.
-/
noncomputable section
namespace Braiding.Link
variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {I t : Finset V} {a : V}

def cone (a : V) (f : Finset V → Q) (s : Finset V) : Q :=
  if a ∈ s then 0 else f (insert a s)

omit [Fintype V] in
theorem sign_first (ha : ∀ x ∈ t, a ≤ x) : sign t a = 1 := by
  have h : t.filter (fun x => x < a) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (ha x hx)
  simp [sign, h]

omit [Fintype V] in
theorem cone_inside (f : Finset V → Q) (ha : ∀ x ∈ t, a ≤ x) (hin : a ∈ t) :
    delta (cone a f) t = f t := by
  unfold delta
  rw [Finset.sum_eq_single_of_mem a hin]
  · simp [cone, sign_first ha, Finset.insert_erase hin]
  · intro x _ hxa
    simp [cone, hxa.symm, hin]

omit [Fintype V] in
theorem cone_outside (f : Finset V → Q) (ha : ∀ x ∈ t, a ≤ x) (hn : a ∉ t) :
    delta f (insert a t) = f t - delta (cone a f) t := by
  have hmin : ∀ x ∈ insert a t, a ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact le_rfl
    · exact ha x h
  unfold delta
  rw [Finset.sum_insert hn, Finset.erase_insert hn, sign_first hmin, one_smul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have hax : a < x := lt_of_le_of_ne (ha x hx) (fun e => hn (e.symm ▸ hx))
  have ha' : a ∉ t.filter (fun y => y < x) := fun he => hn (Finset.mem_filter.mp he).1
  have hsign : sign (insert a t) x = -sign t x := by
    unfold sign
    rw [Finset.filter_insert, ite_eq_left hax, Finset.card_insert_of_notMem ha', pow_succ, mul_neg_one]
  have hne : a ∉ t.erase x := fun he => hn (Finset.mem_erase.mp he).2
  rw [hsign, neg_smul, Finset.erase_insert_of_ne hax.ne, cone, ite_eq_right hne]

/-- For a simplex, every link of a proper face is contractible. -/
theorem reduced_simplex (hs : Finset.univ ∈ X) (hI : I.card < Fintype.card V) (k : ℕ) :
    ReducedLinkExact X Q I k := by
  let s := Finset.univ \ I
  have hs' : s.Nonempty := Finset.sdiff_nonempty_of_card_lt_card (by simpa using hI)
  let a := s.min' hs'
  have ha : a ∉ I := (Finset.mem_sdiff.mp (s.min'_mem hs')).2
  intro f hf
  refine ⟨cone a f, ?_⟩
  intro t ht hk
  have hmin : ∀ x ∈ t, a ≤ x := fun x hx =>
    s.min'_le x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp ht.1 h hx⟩)
  by_cases hin : a ∈ t
  · exact cone_inside f hmin hin
  have hc : inLink X I (insert a t) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro x hi hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact ha hi
      · exact Finset.disjoint_left.mp ht.1 hi h
    · exact (X.isRelLowerSet_faces hs).2 (Finset.subset_univ _)
        ((Finset.insert_nonempty _ _).mono Finset.subset_union_right)
  have he := hf _ hc (by rw [Finset.card_insert_of_notMem hin, hk])
  rw [cone_outside f hmin hin] at he
  exact (sub_eq_zero.mp he).symm

theorem supported_exact_of_simplex {p : ℕ} (hs : Finset.univ ∈ X)
    (hp : p + 1 < Fintype.card V) : SupportedExact X Q p := by
  refine supported_exact_of_links (p+1) ?_ (Nat.lt_succ_self p)
  intro I _ k hk
  exact reduced_simplex hs (by omega) k

#print axioms supported_exact_of_simplex

end Braiding.Link
