import Braiding.LinkExact

/-!
# The coface subcomplex is an orientation twist of the augmented link

All link faces use the ambient vertex order. A face t of the link of I
is disjoint from I and has I ∪ t in X. This indexing uses exactly the link
vertices, with no extra isolated vertices. The empty link face is allowed.
We index its augmented cochains by cardinality k, hence by degree k-1.
-/
noncomputable section
namespace Braiding.Link
open GeneralSphereT.SimplicialCochain

variable {V Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {I t : Finset V} {n : ℕ}

def sign (s : Finset V) (x : V) : ℤ := (-1 : ℤ) ^ (s.filter fun y => y < x).card

/-- Ordinary alternating coboundary, including the augmentation at a vertex. -/
def delta (f : Finset V → Q) (s : Finset V) : Q :=
  ∑ x ∈ s, sign s x • f (s.erase x)

def inLink (X : AbstractSimplicialComplex V) (I t : Finset V) : Prop :=
  Disjoint I t ∧ I ∪ t ∈ X

/-- Reduced H^(k-1) of the link vanishes. Only values on k-element link
faces matter for f. Its primitive g is evaluated on (k-1)-element faces.
For k = 0 the conclusion requires f to vanish on the empty face. -/
def ReducedLinkExact (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q]
    (I : Finset V) (k : ℕ) : Prop :=
  ∀ f : Finset V → Q, (∀ t, inLink X I t → t.card = k + 1 → delta f t = 0) →
    ∃ g : Finset V → Q, ∀ t, inLink X I t → t.card = k → delta g t = f t

/-- Vanishing below the top degree of each link, including the whole
complex for I = ∅. A d-sphere has links of dimension d - I.card. -/
def LinkVanishing (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q] (d : ℕ) :=
  ∀ I : Finset V, (I = ∅ ∨ I ∈ X) → ∀ k : ℕ, I.card + k ≤ d → ReducedLinkExact X Q I k

/-- The signs from moving the distinguished vertices past the link vertices. -/
def twist (I t : Finset V) : ℤ := ∏ x ∈ t, sign I x

omit [Fintype V] in
theorem twist_sq (I t : Finset V) : twist I t * twist I t = 1 := by
  unfold twist
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro x _
  unfold sign
  rcases neg_one_pow_eq_or (R := ℤ) (I.filter fun y => y < x).card with h | h <;> rw [h] <;> simp

omit [Fintype V] in
theorem sign_union (h : Disjoint I t) (x : V) : sign (I ∪ t) x = sign I x * sign t x := by
  have hd : Disjoint (I.filter fun y => y < x) (t.filter fun y => y < x) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold sign
  rw [Finset.filter_union, Finset.card_union_of_disjoint hd, pow_add]

def lift (I : Finset V) (f : Finset V → Q) (s : Finset V) : Q :=
  if I ⊆ s then twist I (s \ I) • f (s \ I) else 0

def read (I : Finset V) (f : Finset V → Q) (t : Finset V) : Q :=
  twist I t • f (I ∪ t)

omit [Fintype V] in
theorem lift_read {f : Finset V → Q} (hf : ∀ s, ¬ I ⊆ s → f s = 0) :
    lift I (read I f) = f := by
  funext s
  by_cases hi : I ⊆ s
  · have he : I ∪ (s \ I) = s := by
      rw [Finset.union_comm, Finset.sdiff_union_of_subset hi]
    simp only [lift, hi, ↓reduceIte, read, smul_smul, twist_sq, one_smul, he]
  · simp [lift, hi, hf s hi]

omit [Fintype V] in
theorem lift_union (f : Finset V → Q) (h : Disjoint I t) :
    lift I f (I ∪ t) = twist I t • f t := by
  have he : (I ∪ t) \ I = t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h₁ | h₁,h₂⟩
      · exact (h₂ h₁).elim
      · exact h₁
    · exact fun hx => ⟨Or.inr hx,fun hi => Finset.disjoint_left.mp h hi hx⟩
  have hs : I ⊆ I ∪ t := Finset.subset_union_left
  simp [lift, hs, he]

omit [Fintype V] in
theorem delta_off (f : Finset V → Q) (h : ¬ I ⊆ t) : delta (lift I f) t = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  have hn : ¬ I ⊆ t.erase x := fun he => h (he.trans (Finset.erase_subset _ _))
  simp [lift, hn]

omit [Fintype V] in
/-- The incidence signs for deleting link vertices account for the entire
orientation twist. Terms deleting vertices of I vanish separately. -/
theorem delta_union (f : Finset V → Q) (h : Disjoint I t) :
    delta (lift I f) (I ∪ t) = twist I t • delta f t := by
  unfold delta
  rw [Finset.sum_union h]
  have hz : (∑ x ∈ I, sign (I ∪ t) x • lift I f ((I ∪ t).erase x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hn : ¬ I ⊆ (I ∪ t).erase x := fun he => Finset.notMem_erase x _ (he hx)
    simp [lift, hn]
  rw [hz, zero_add, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hn : x ∉ I := fun hi => Finset.disjoint_left.mp h hi hx
  have hd : Disjoint I (t.erase x) := h.mono_right (Finset.erase_subset _ _)
  have ht : twist I t = sign I x * twist I (t.erase x) :=
    (Finset.mul_prod_erase t (sign I) hx).symm
  rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hn, lift_union _ hd,
    sign_union h, smul_smul, ht, smul_smul, mul_right_comm]

/-- Realize an ambient function on the simplices of a fixed degree. -/
def fromTable (X : AbstractSimplicialComplex V) (n : ℕ) (f : Finset V → Q) :
    Cochain X n Q :=
  Finsupp.equivFunOnFinite.symm fun σ => f σ.val

def toTable (z : Cochain X n Q) (s : Finset V) : Q := by
  classical
  exact if h : s ∈ X ∧ s.card = n+1 then z ⟨s,h⟩ else 0

omit [LinearOrder V] [Fintype V] in
theorem toTable_apply (z : Cochain X n Q) (σ : Simplex X n) : toTable z σ.val = z σ := by
  classical
  simp [toTable, σ.property]

omit [LinearOrder V] in
theorem from_to (z : Cochain X n Q) : fromTable X n (toTable z) = z := by
  apply Finsupp.ext
  exact toTable_apply z

theorem differential (f : Finset V → Q) (σ : Simplex X (n+1)) :
    coboundary X n (fromTable X n f) σ = delta f σ.val := by
  rw [coboundary_apply, delta, ← Finset.sum_coe_sort σ.val]
  rfl

/-- A closed supported ambient table restricts to a reduced link cocycle. -/
theorem read_closed (z : Cochain X n Q)
    (hs : ∀ σ : Simplex X n, ¬ I ⊆ σ.val → z σ = 0)
    (hz : coboundary X n z = 0) (ht : inLink X I t)
    (hcard : I.card + t.card = n + 2) : delta (read I (toTable z)) t = 0 := by
  classical
  have support : ∀ s, ¬ I ⊆ s → toTable z s = 0 := by
    intro s hn
    unfold toTable
    split
    · next h => exact hs ⟨s,h⟩ hn
    · rfl
  let τ : Simplex X (n+1) := ⟨I ∪ t,ht.2,(Finset.card_union_of_disjoint ht.1).trans hcard⟩
  have h := differential (toTable z) τ
  rw [from_to,hz,Finsupp.zero_apply] at h
  have h' := delta_union (read I (toTable z)) ht.1
  rw [lift_read support, ← show (0 : Q) = delta (toTable z) (I ∪ t) from h] at h'
  rw [← one_smul ℤ (delta (read I (toTable z)) t), ← twist_sq I t, mul_smul, ← h', smul_zero]

theorem supported_exact_of_links (d : ℕ) (h : LinkVanishing X Q d)
    {p : ℕ} (hp : p < d) : SupportedExact X Q p := by
  intro I r hr z hs hz
  by_cases existsFace : ∃ σ : Simplex X (r+1), I ⊆ σ.val
  · obtain ⟨σ,hσ⟩ := existsFace
    have hi : I = ∅ ∨ I ∈ X := by
      rcases I.eq_empty_or_nonempty with h0 | hn
      · exact Or.inl h0
      · exact Or.inr ((X.isRelLowerSet_faces σ.property.1).2 hσ hn)
    have hle : I.card ≤ r + 2 := (Finset.card_le_card hσ).trans_eq σ.property.2
    let k := r + 2 - I.card
    have hk : I.card + k = r + 2 := Nat.add_sub_of_le hle
    obtain ⟨g,hg⟩ := h I hi k (by omega) (read I (toTable z))
      (fun _ ht hcard => read_closed z hs hz ht (by omega))
    refine ⟨fromTable X r (lift I g), ?_, ?_⟩
    · intro τ hτ
      change lift I g τ.val = 0
      simp [lift,hτ]
    · apply Finsupp.ext
      intro τ
      rw [differential]
      by_cases hin : I ⊆ τ.val
      · let t := τ.val \ I
        have hu : I ∪ t = τ.val := (Finset.union_comm _ _).trans
          (Finset.sdiff_union_of_subset hin)
        have ht : inLink X I t := ⟨Finset.sdiff_disjoint.symm, by rw [hu]; exact τ.property.1⟩
        have hct : t.card = k := by
          rw [show t = τ.val \ I from rfl, Finset.card_sdiff_of_subset hin, τ.property.2]
        calc
          _ = delta (lift I g) (I ∪ t) := congrArg _ hu.symm
          _ = twist I t • delta g t := delta_union _ ht.1
          _ = twist I t • read I (toTable z) t := by rw [hg _ ht hct]
          _ = z τ := by rw [read, hu, toTable_apply, smul_smul, twist_sq, one_smul]
      · rw [delta_off _ hin, hs τ hin]
  · refine ⟨0,fun _ _ => rfl,?_⟩
    rw [map_zero]
    exact Finsupp.ext fun σ => (hs σ (fun hσ => existsFace ⟨σ,hσ⟩)).symm

#print axioms supported_exact_of_links

end Braiding.Link
