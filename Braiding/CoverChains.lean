import Formalization.Transport.TriangulatedSphere

/-! Acyclic carriers on ordinary (unnormalized) integral simplicial chains.
The support of a chain in an intersection is a span of its actual simplices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial
open GeneralSphereT.Transport.SpatialPair
namespace Braiding.Carried

abbrev C (X : SSet.{0}) := X.chainComplex Z
variable {X Y : SSet.{0}} {I : Type}

def aug (X : SSet.{0}) : (C X).X 0 ⟶ Z := desc X fun _ => (1 : ℤ)

theorem aug_gen (x : X _⦋0⦌) : aug X (gen X x) = 1 := desc_gen X _ x

theorem d_aug (X : SSet.{0}) : (C X).d 1 0 ≫ aug X = 0 := by
  apply gen_ext
  intro x
  change aug X ((C X).d (0+1) 0 (gen X x)) = 0
  rw [gen_boundary, Fin.sum_univ_two]
  simp
  rw [aug_gen, aug_gen, add_neg_cancel]

structure Family (X : SSet.{0}) (I : Type) where
  tags : ∀ {n : ℕ}, X _⦋n⦌ → Set I
  cover : ∀ {n : ℕ} (x : X _⦋n⦌), (tags x).Nonempty
  face : ∀ {n : ℕ} (x : X _⦋n+1⦌) (i : Fin (n+2)), tags x ⊆ tags (X.δ i x)

variable (A : Family X I) (B : Family Y I) {n m : ℕ}

def Family.loc (J : Set I) (n : ℕ) : Submodule ℤ ((C X).X n) :=
  Submodule.span ℤ (gen X '' {x : X _⦋n⦌ | J ⊆ A.tags x})

theorem Family.mono {J K : Set I} (h : J ⊆ K) : A.loc K n ≤ A.loc J n :=
  Submodule.span_mono (Set.image_mono fun _ hx => h.trans hx)

theorem Family.mem (x : X _⦋n⦌) : gen X x ∈ A.loc (A.tags x) n :=
  Submodule.subset_span ⟨x,Set.Subset.rfl,rfl⟩

def Local (u : (C X).X n ⟶ (C Y).X m) :=
  ∀ (J : Set I) z, z ∈ A.loc J n → u z ∈ B.loc J m

theorem on_gen (u : (C X).X n ⟶ (C Y).X m)
    (h : ∀ x, u (gen X x) ∈ B.loc (A.tags x) m) : Local A B u := by
  intro J
  suffices A.loc J n ≤ (B.loc J m).comap u.hom from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact B.mono hx (h x)

theorem d_local : Local A A ((C X).d (n+1) n) := by
  apply on_gen
  intro x
  rw [gen_boundary]
  exact Submodule.sum_mem _ fun i _ => (A.loc (A.tags x) n).toAddSubgroup.zsmul_mem (A.mono (A.face x i) (A.mem _)) _

def Cycle (X : SSet.{0}) (n : ℕ) : (C X).X n → Prop := by
  cases n with
  | zero => exact fun z => aug X z = 0
  | succ k => exact fun z => (C X).d (k+1) k z = 0

theorem boundary_cycle (z : (C X).X (n+1)) : Cycle X n ((C X).d (n+1) n z) := by
  cases n with
  | zero => exact ConcreteCategory.congr_hom (d_aug X) z
  | succ k => exact ConcreteCategory.congr_hom ((C X).d_comp_d _ _ _) z

def Fills (A : Family X I) : Prop :=
  ∀ (J : Set I), J.Nonempty → (∃ x : X _⦋0⦌, J ⊆ A.tags x) →
    ∀ n z, z ∈ A.loc J n → Cycle X n z →
      ∃ w, w ∈ A.loc J (n+1) ∧ (C X).d (n+1) n w = z

def Refines (A : Family X I) (B : Family Y I) : Prop :=
  ∀ x : X _⦋0⦌, ∃ y : Y _⦋0⦌, A.tags x ⊆ B.tags y

theorem Family.vertex (x : X _⦋n⦌) : ∃ y : X _⦋0⦌, A.tags x ⊆ A.tags y := by
  induction n with
  | zero => exact ⟨x,Set.Subset.rfl⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (X.δ 0 x)
    exact ⟨y,(A.face x 0).trans hy⟩

theorem lift (hr : Refines A B) (hf : Fills B) (u : (C X).X n ⟶ (C Y).X m)
    (hl : Local A B u) (hz : ∀ z, Cycle Y m (u z)) :
    ∃ v : (C X).X n ⟶ (C Y).X (m+1), Local A B v ∧ v ≫ (C Y).d (m+1) m = u := by
  have h (x : X _⦋n⦌) : ∃ w, w ∈ B.loc (A.tags x) (m+1) ∧
      (C Y).d (m+1) m w = u (gen X x) := by
    obtain ⟨y,hy⟩ := A.vertex x
    obtain ⟨b,hb⟩ := hr y
    exact hf _ (A.cover x) ⟨b,hy.trans hb⟩ m _ (hl _ _ (A.mem x)) (hz _)
  choose v hv he using h
  refine ⟨desc X (B:=(C Y).X (m+1)) v,on_gen _ _ _ ?_,?_⟩
  · intro x
    rw [desc_gen]
    exact hv x
  · apply gen_ext
    intro x
    change (C Y).d (m+1) m (desc X _ (gen X x)) = _
    rw [desc_gen]
    exact he x

end Braiding.Carried
