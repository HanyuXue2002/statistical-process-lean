import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Equiv
/-!
# Symmetric hopping and gauge-time duality

Finite-dimensional statements of Theorems 2.1 and 3.1. The input is the
monomial action of the elementary operators, their commuting square, and
(for the duality isomorphism only) the conjugate triangle laws. No topology,
choice of path integral or double commutant theorem is needed here.
-/

noncomputable section
open Matrix
set_option linter.unusedSectionVars false
namespace Braiding.Duality

variable {Y S R A B : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [Fintype R]

abbrev Op (Y : Type) := Matrix Y Y ℂ

/-- Matrix columns are labelled by the starting state. -/
structure Moves (Y S A : Type) where
  shift : S → Equiv.Perm Y
  phase : S → Y → ℂ
  unit : ∀ s y, star (phase s y) * phase s y = 1
  label : Y → A
  onto : Function.Surjective label
  free : ∀ y, Function.Injective (fun s => shift s y)

def diag (a : Y → A) (f : A → ℂ) : Op Y := Matrix.diagonal (f ∘ a)

namespace Moves

variable (U : Moves Y S A)

def op (s : S) : Op Y :=
  Matrix.of (fun i j => if i = U.shift s j then U.phase s j else 0)

theorem phase_ne (s : S) (y : Y) : U.phase s y ≠ 0 := by
  intro h
  simpa [h] using U.unit s y

@[simp] theorem op_apply (s : S) (i j : Y) :
    U.op s i j = if i = U.shift s j then U.phase s j else 0 := rfl

theorem mul_op (M : Op Y) (s : S) (i j : Y) :
    (M * U.op s) i j = M i (U.shift s j) * U.phase s j := by
  simp [Matrix.mul_apply, mul_ite]

theorem op_mul (M : Op Y) (s : S) (i j : Y) :
    (U.op s * M) (U.shift s i) j = U.phase s i * M i j := by
  simp [Matrix.mul_apply, ite_mul]

def expand (f : S → A → ℂ) : Op Y :=
  ∑ s : S, U.op s * diag U.label (f s)

theorem expand_apply (f : S → A → ℂ) (s : S) (y : Y) :
    U.expand f (U.shift s y) y = U.phase s y * f s (U.label y) := by
  classical
  have h : ∀ s t, U.shift s y = U.shift t y ↔ s = t := fun _ _ => (U.free y).eq_iff
  simp [expand, Matrix.sum_apply, diag, h, ite_mul]

theorem expand_injective : Function.Injective U.expand := by
  intro f g h
  funext s a
  obtain ⟨y,rfl⟩ := U.onto a
  apply mul_left_cancel₀ (U.phase_ne s y)
  rw [← U.expand_apply, ← U.expand_apply, h]

end Moves


/-- Both labels are orbit maps. Each family acts freely on the fibres of
the other label, and the two monomial matrices commute. -/
structure Pair (U : Moves Y S A) (V : Moves Y R B) : Prop where
  fibU : ∀ i j, V.label i = V.label j ↔ ∃ s, i = U.shift s j
  fibV : ∀ i j, U.label i = U.label j ↔ ∃ r, i = V.shift r j
  square : ∀ s r, U.op s * V.op r = V.op r * U.op s

namespace Moves
variable (U : Moves Y S A)

def gens : Set (Op Y) := Set.range U.op ∪ Set.range (diag U.label)

def alg : Subalgebra ℂ (Op Y) := Algebra.adjoin ℂ U.gens

theorem op_mem (s : S) : U.op s ∈ U.alg :=
  Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩)

theorem diag_mem (f : A → ℂ) : diag U.label f ∈ U.alg :=
  Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)

theorem expand_mem (f : S → A → ℂ) : U.expand f ∈ U.alg :=
  U.alg.sum_mem (fun s _ => U.alg.mul_mem (U.op_mem s) (U.diag_mem (f s)))

theorem diag_comm (b : Y → B) (h : ∀ s y, b (U.shift s y) = b y) (s : S) (g : B → ℂ) :
    U.op s * diag b g = diag b g * U.op s := by
  ext i j
  by_cases he : i = U.shift s j
  · subst i
    simp [diag, h s j, mul_comm]
  · simp [diag, he]

theorem op_unitary (s : S) : star (U.op s) * U.op s = 1 := by
  ext i j
  rw [U.mul_op, Matrix.star_apply, U.op_apply]
  by_cases h : i = j
  · subst i
    simp only [↓reduceIte, U.unit, Matrix.one_apply_eq]
  · simp [h, Ne.symm h]

theorem op_unitary' (s : S) : U.op s * star (U.op s) = 1 := by
  ext i j
  obtain ⟨k, rfl⟩ := (U.shift s).surjective i
  rw [U.op_mul, Matrix.star_apply, U.op_apply]
  by_cases h : j = U.shift s k
  · subst j
    simp only [↓reduceIte, Matrix.one_apply_eq]
    rw [mul_comm, U.unit]
  · simp [h, Ne.symm h]

end Moves

namespace Pair
variable {U : Moves Y S A} {V : Moves Y R B} (p : Pair U V)
include p

theorem symm : Pair V U :=
  ⟨p.fibV, p.fibU, fun r s => (p.square s r).symm⟩

theorem commute : U.alg ≤ Subalgebra.centralizer ℂ (V.alg : Set (Op Y)) := by
  have h : ∀ m ∈ U.gens, ∀ n ∈ V.gens, m * n = n * m := by
    rintro _ (⟨s,rfl⟩ | ⟨f,rfl⟩) _ (⟨r,rfl⟩ | ⟨g,rfl⟩)
    · exact p.square s r
    · exact U.diag_comm V.label (fun t y => (p.fibU _ _).mpr ⟨t, rfl⟩) s g
    · exact (V.diag_comm U.label (fun t y => (p.fibV _ _).mpr ⟨t, rfl⟩) r f).symm
    · ext i j
      by_cases h : i = j
      · subst i
        simp [diag, mul_comm]
      · simp [diag, h]
  apply Algebra.adjoin_le
  intro m hm
  have k : V.alg ≤ Subalgebra.centralizer ℂ {m} := by
    apply Algebra.adjoin_le
    intro n hn
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro m' hm'
    have eq : m' = m := hm'
    rw [eq]
    exact h m hm n hn
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  intro n hn
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp (k hn) m rfl).symm


/-- One representative for each U label suffices to determine a matrix
commuting with the V generators. -/
theorem expand_of_commute {M : Op Y}
    (hop : ∀ r, V.op r * M = M * V.op r)
    (hdiag : ∀ g, diag V.label g * M = M * diag V.label g) :
    ∃! f, U.expand f = M := by
  classical
  obtain ⟨base, hb⟩ := U.onto.hasRightInverse
  let f := fun s a => M (U.shift s (base a)) (base a) / U.phase s (base a)
  have heq : U.expand f = M := by
    have hC := (Subalgebra.mem_centralizer_iff ℂ).mp (p.commute (U.expand_mem f))
    have hbase : ∀ i a, U.expand f i (base a) = M i (base a) := by
      intro i a
      by_cases he : V.label i = V.label (base a)
      · obtain ⟨s, rfl⟩ := (p.fibU _ _).mp he
        rw [U.expand_apply, hb a]
        exact mul_div_cancel₀ _ (U.phase_ne s _)
      · let g := fun x : B => if x = V.label i then (1 : ℂ) else 0
        have zero (N : Op Y) (hn : diag V.label g * N = N * diag V.label g) :
            N i (base a) = 0 := by
          have hi := congrArg (fun m : Op Y => m i (base a)) hn
          simpa [diag, g, Ne.symm he] using hi
        rw [zero _ (hC _ (V.diag_mem g)), zero _ (hdiag g)]
    ext i j
    obtain ⟨r, hr⟩ := (p.fibV j (base (U.label j))).mp (hb _).symm
    obtain ⟨k, rfl⟩ := (V.shift r).surjective i
    apply mul_right_cancel₀ (V.phase_ne r (base (U.label j)))
    calc
      _ = (U.expand f * V.op r) (V.shift r k) (base (U.label j)) := by rw [V.mul_op, ← hr]
      _ = (M * V.op r) (V.shift r k) (base (U.label j)) := by
        rw [← hC _ (V.op_mem r), ← hop r, V.op_mul, V.op_mul, hbase]
      _ = _ := by rw [V.mul_op, ← hr]
  exact ⟨f, heq, fun g hg => U.expand_injective (hg.trans heq.symm)⟩

theorem commutant : Subalgebra.centralizer ℂ (V.alg : Set (Op Y)) = U.alg := by
  apply le_antisymm _ p.commute
  intro M hm
  have hc := (Subalgebra.mem_centralizer_iff ℂ).mp hm
  obtain ⟨f,rfl,_⟩ := p.expand_of_commute
    (fun r => hc _ (V.op_mem r)) (fun g => hc _ (V.diag_mem g))
  exact U.expand_mem f

theorem normal_form (M : Op Y) : M ∈ U.alg ↔ ∃! f, U.expand f = M := by
  constructor
  · intro hm
    rw [← p.commutant] at hm
    have hc := (Subalgebra.mem_centralizer_iff ℂ).mp hm
    exact p.expand_of_commute (fun r => hc _ (V.op_mem r)) (fun g => hc _ (V.diag_mem g))
  · rintro ⟨f,rfl,_⟩
    exact U.expand_mem f

theorem star_closed (M : Op Y) (h : M ∈ U.alg) : star M ∈ U.alg := by
  have hc := (Subalgebra.mem_centralizer_iff ℂ).mp (p.commute h)
  rw [p.normal_form]
  apply p.expand_of_commute
  · intro r
    have he := congrArg star (hc _ (V.op_mem r))
    rw [star_mul, star_mul] at he
    calc
      _ = V.op r * (star M * star (V.op r)) * V.op r := by
        rw [mul_assoc, mul_assoc, V.op_unitary, mul_one]
      _ = _ := by rw [he, ← mul_assoc, V.op_unitary', one_mul]
  · intro g
    have he := congrArg star (hc _ (V.diag_mem (fun b => star (g b))))
    have hg : star (diag V.label (fun b => star (g b))) = diag V.label g := by
      ext i j
      by_cases hij : i = j
      · subst i
        simp [diag]
      · simp [diag, hij, Ne.symm hij]
    rw [star_mul, star_mul, hg] at he
    exact he.symm

end Pair


section Matter

variable [AddCommGroup S] [AddCommGroup A] (d : S →+ A) [DecidableEq S]

/-- The vacuum orbit is the image of d, not all flat fields. -/
def matter (u : S → S → ℂ) (hu : ∀ s y, star (u s y) * u s y = 1) :
    Moves S S d.range where
  shift s := Equiv.addRight s
  phase := u
  unit := hu
  label := d.rangeRestrict
  onto := d.rangeRestrict_surjective
  free _ := fun _ _ h => add_left_cancel h

def symmetries (v : d.ker → S → ℂ) (hv : ∀ z y, star (v z y) * v z y = 1) :
    Moves S d.ker Unit where
  shift z := Equiv.addRight z.val
  phase := v
  unit := hv
  label _ := ()
  onto := fun _ => ⟨0, rfl⟩
  free _ := fun _ _ h => Subtype.ext (add_left_cancel h)

variable (u : S → S → ℂ) (v : d.ker → S → ℂ)
    (hu : ∀ s y, star (u s y) * u s y = 1) (hv : ∀ z y, star (v z y) * v z y = 1)
    (sq : ∀ s z, (matter d u hu).op s * (symmetries d v hv).op z =
                 (symmetries d v hv).op z * (matter d u hu).op s)
include sq

theorem matter_pair : Pair (matter d u hu) (symmetries d v hv) := by
  refine ⟨?_, ?_, sq⟩
  · intro i j
    exact ⟨fun _ => ⟨i-j, by change i = j + (i-j); abel⟩, fun _ => rfl⟩
  · intro i j
    constructor
    · intro h
      have he : d i = d j := congrArg Subtype.val h
      refine ⟨⟨i-j, ?_⟩, ?_⟩
      · show d (i-j) = 0
        rw [map_sub, he, sub_self]
      · change i = j + (i-j)
        abel
    · rintro ⟨z,rfl⟩
      apply Subtype.ext
      change d (j + z.val) = d j
      rw [map_add, show d z.val = 0 from z.property, add_zero]

/-- Theorem 2.1, with the full commutant identified as the *linear span*
of the symmetry matrices. The proof does not need a group law for them. -/
theorem elementary_hopping_algebra [Fintype d.ker] :
    (∀ M : Op S, (∀ z, (symmetries d v hv).op z * M = M * (symmetries d v hv).op z) ↔
      ∃! f, (matter d u hu).expand f = M) ∧
    (Subalgebra.centralizer ℂ ((matter d u hu).alg : Set (Op S))).toSubmodule =
      Submodule.span ℂ (Set.range (symmetries d v hv).op) := by
  have p := matter_pair d u v hu hv sq
  constructor
  · intro M
    constructor
    · intro h
      apply p.expand_of_commute h
      intro g
      ext i j
      rw [diag, Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact mul_comm _ _
    · rintro ⟨f,rfl,_⟩ z
      exact (Subalgebra.mem_centralizer_iff ℂ).mp (p.commute ((matter d u hu).expand_mem f))
        _ ((symmetries d v hv).op_mem z)
  · rw [p.symm.commutant]
    apply le_antisymm
    · intro M hm
      obtain ⟨f,rfl,_⟩ := (p.symm.normal_form M).mp hm
      apply Submodule.sum_mem
      intro z _
      have h : (symmetries d v hv).op z * diag (symmetries d v hv).label (f z) =
          f z () • (symmetries d v hv).op z := by
        ext i j
        rw [diag, Matrix.mul_diagonal, Matrix.smul_apply]
        exact mul_comm _ _
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact (symmetries d v hv).op_mem z

end Matter


/-- A basis permutation with a phase attached to each ket. Its action on
matrices includes coefficient conjugation. -/
structure Mirror (U V : Moves Y S A) where
  perm : Equiv.Perm Y
  k : Y → ℂ
  unit : ∀ y, star (k y) * k y = 1
  label : ∀ y, V.label (perm y) = U.label y
  shift : ∀ s y, perm (U.shift s y) = V.shift s (perm y)
  triangle : ∀ s y, k (U.shift s y) =
    U.phase s y * V.phase s (perm y) * k y

namespace Mirror
variable {U V : Moves Y S A} (J : Mirror U V)

def act : Op Y →+ Op Y where
  toFun M := Matrix.of fun i j =>
    J.k (J.perm.symm i) * star (M (J.perm.symm i) (J.perm.symm j)) * star (J.k (J.perm.symm j))
  map_zero' := by ext; simp
  map_add' M N := by ext; simp [mul_add, add_mul]

theorem at_perm (M : Op Y) (i j : Y) :
    J.act M (J.perm i) (J.perm j) = J.k i * star (M i j) * star (J.k j) := by
  simp [act]

theorem injective : Function.Injective J.act := by
  intro M N h
  ext i j
  have hu (x : Y) : J.k x ≠ 0 := by
    intro hx
    simpa [hx] using J.unit x
  have a := congrArg (fun P : Op Y => P (J.perm i) (J.perm j)) h
  change J.act M (J.perm i) (J.perm j) = J.act N (J.perm i) (J.perm j) at a
  rw [J.at_perm, J.at_perm] at a
  exact star_injective (mul_left_cancel₀ (hu i) (mul_right_cancel₀ (star_ne_zero.mpr (hu j)) a))

theorem mul (M N : Op Y) : J.act (M * N) = J.act M * J.act N := by
  ext i j
  obtain ⟨x,rfl⟩ := J.perm.surjective i
  obtain ⟨y,rfl⟩ := J.perm.surjective j
  rw [J.at_perm, Matrix.mul_apply, Matrix.mul_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_equiv J.perm
  intro z
  rw [J.at_perm, J.at_perm, star_mul]
  calc
    _ = (J.k x * star (M x z)) * (star (J.k z) * J.k z) *
        (star (N z y) * star (J.k y)) := by rw [J.unit]; ring
    _ = _ := by ring

theorem adjoint (M : Op Y) : J.act (star M) = star (J.act M) := by
  ext i j
  obtain ⟨x,rfl⟩ := J.perm.surjective i
  obtain ⟨y,rfl⟩ := J.perm.surjective j
  rw [J.at_perm, Matrix.star_apply, Matrix.star_apply, J.at_perm, star_mul, star_mul,
      star_star, star_star]
  ring

theorem scalar (c : ℂ) (M : Op Y) : J.act (c • M) = star c • J.act M := by
  ext i j
  obtain ⟨x,rfl⟩ := J.perm.surjective i
  obtain ⟨y,rfl⟩ := J.perm.surjective j
  rw [J.at_perm, Matrix.smul_apply, Matrix.smul_apply, J.at_perm, smul_eq_mul, smul_eq_mul, star_mul]
  ring

theorem diagonal (f : A → ℂ) :
    J.act (diag U.label f) = diag V.label (fun a => star (f a)) := by
  ext i j
  obtain ⟨x,rfl⟩ := J.perm.surjective i
  obtain ⟨y,rfl⟩ := J.perm.surjective j
  rw [J.at_perm, diag, diag, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst x
    simp only [↓reduceIte, Function.comp_apply, J.label]
    rw [mul_comm, ← mul_assoc, J.unit, one_mul]
  · simp [h]

theorem generator (s : S) : J.act (U.op s) = V.op s := by
  ext i j
  obtain ⟨x,rfl⟩ := J.perm.surjective i
  obtain ⟨y,rfl⟩ := J.perm.surjective j
  rw [J.at_perm, U.op_apply, V.op_apply, ← J.shift]
  by_cases h : x = U.shift s y
  · subst x
    simp only [↓reduceIte]
    rw [J.triangle]
    calc
      _ = (star (U.phase s y) * U.phase s y) * (star (J.k y) * J.k y) *
          V.phase s (J.perm y) := by ring
      _ = _ := by rw [U.unit, J.unit, one_mul, one_mul]
  · simp [h]

theorem expansion (f : S → A → ℂ) :
    J.act (U.expand f) = V.expand (fun s a => star (f s a)) := by
  simp only [Moves.expand, map_sum, J.mul, J.generator, J.diagonal]

end Mirror


variable {U V : Moves Y S A}

/-- The specified conjugate-linear, order-preserving star isomorphism.
Star preservation is written with ambient adjoints since the two algebras
were built as ordinary generated subalgebras. Their star closure is proved
by `Pair.star_closed`. -/
structure IsDuality (U V : Moves Y S A) (F : U.alg →+ V.alg) : Prop where
  bijective : Function.Bijective F
  scalar : ∀ (c : ℂ) M, F (c • M) = star c • F M
  mul : ∀ M N, F (M * N) = F M * F N
  adjoint : ∀ M N : U.alg, (N : Op Y) = star (M : Op Y) → (F N : Op Y) = star (F M : Op Y)
  generator : ∀ s, (F ⟨U.op s, U.op_mem s⟩ : Op Y) = V.op s
  diagonal : ∀ f, (F ⟨diag U.label f, U.diag_mem f⟩ : Op Y) =
    diag V.label (fun a => star (f a))

theorem IsDuality.on_expansion {F : U.alg →+ V.alg} (h : IsDuality U V F)
    (f : S → A → ℂ) :
    (F ⟨U.expand f, U.expand_mem f⟩ : Op Y) = V.expand (fun s a => star (f s a)) := by
  have he : (⟨U.expand f, U.expand_mem f⟩ : U.alg) =
      ∑ s : S, (⟨U.op s, U.op_mem s⟩ : U.alg) * ⟨diag U.label (f s), U.diag_mem (f s)⟩ := by
    apply Subtype.ext
    simp [Moves.expand]
  rw [he, map_sum]
  simp only [h.mul]
  simp [Moves.expand, h.generator, h.diagonal]

theorem unique_duality (p : Pair U V) (J : Mirror U V) :
    ∃! F : U.alg →+ V.alg, IsDuality U V F := by
  have inside : ∀ M : U.alg, J.act M.val ∈ V.alg := by
    rintro ⟨M,hM⟩
    obtain ⟨f,rfl,_⟩ := (p.normal_form M).mp hM
    exact (p.symm.normal_form _).mpr
      ⟨_, (J.expansion f).symm, fun g hg => V.expand_injective (hg.trans (J.expansion f))⟩
  let F : U.alg →+ V.alg := {
    toFun := fun M => ⟨J.act M.val, inside M⟩
    map_zero' := Subtype.ext (map_zero J.act)
    map_add' := fun M N => Subtype.ext (map_add J.act M.val N.val)
  }
  have hF : IsDuality U V F := by
    constructor
    · constructor
      · intro M N h
        exact Subtype.ext (J.injective (congrArg Subtype.val h))
      · rintro ⟨N,hN⟩
        obtain ⟨f,rfl,_⟩ := (p.symm.normal_form N).mp hN
        let g := fun s a => star (f s a)
        refine ⟨⟨U.expand g, U.expand_mem g⟩, Subtype.ext ?_⟩
        change J.act (U.expand g) = V.expand f
        rw [J.expansion]
        simp only [g, star_star]
    · exact fun c M => Subtype.ext (J.scalar c M.val)
    · exact fun M N => Subtype.ext (J.mul M.val N.val)
    · intro M N h
      change J.act N.val = star (J.act M.val)
      rw [h, J.adjoint]
    · exact J.generator
    · exact J.diagonal
  refine ⟨F,hF,?_⟩
  intro G hG
  apply AddMonoidHom.ext
  rintro ⟨M,hM⟩
  obtain ⟨f,rfl,_⟩ := (p.normal_form M).mp hM
  exact Subtype.ext ((hG.on_expansion f).trans (hF.on_expansion f).symm)


section Background

variable [AddCommGroup S] [AddCommGroup A] [Fintype A] [DecidableEq S] [DecidableEq A]
    (d : S →+ A)

def time (u : S → S × A → ℂ) (hu : ∀ s y, star (u s y) * u s y = 1) :
    Moves (S × A) S A where
  shift s := Equiv.addRight (s, (0 : A))
  phase := u
  unit := hu
  label y := y.2 + d y.1
  onto a := ⟨(0,a), by simp⟩
  free _ := fun _ _ h => congrArg Prod.fst (add_left_cancel h)

/-- Gauge steps are indexed by s so that the operator is T(-s). -/
def gauge (v : S → S × A → ℂ) (hv : ∀ s y, star (v s y) * v s y = 1) :
    Moves (S × A) S A where
  shift s := Equiv.addRight (-s, d s)
  phase := v
  unit := hv
  label y := y.2
  onto a := ⟨(0,a), rfl⟩
  free _ := fun _ _ h => neg_injective (congrArg Prod.fst (add_left_cancel h))

def flip : Equiv.Perm (S × A) where
  toFun y := (-y.1, y.2 + d y.1)
  invFun y := (-y.1, y.2 + d y.1)
  left_inv y := by simp
  right_inv y := by simp

variable (u v : S → S × A → ℂ)
    (hu : ∀ s y, star (u s y) * u s y = 1) (hv : ∀ s y, star (v s y) * v s y = 1)
    (sq : ∀ s t, (time d u hu).op s * (gauge d v hv).op t =
                 (gauge d v hv).op t * (time d u hu).op s)

include sq in
theorem background_pair : Pair (time d u hu) (gauge d v hv) := by
  refine ⟨?_, ?_, sq⟩
  · rintro ⟨φ,a⟩ ⟨ψ,b⟩
    constructor
    · intro h
      change a = b at h
      refine ⟨φ-ψ, ?_⟩
      change (φ,a) = (ψ + (φ-ψ),b+0)
      rw [add_zero, h, add_comm ψ, sub_add_cancel]
    · rintro ⟨s,h⟩
      change a = b
      have hh : a = b + 0 := congrArg Prod.snd h
      exact hh.trans (add_zero _)
  · rintro ⟨φ,a⟩ ⟨ψ,b⟩
    constructor
    · intro h
      change a + d φ = b + d ψ at h
      refine ⟨ψ-φ, ?_⟩
      change (φ,a) = (ψ + -(ψ-φ), b + d (ψ-φ))
      have h' : a = b + d (ψ-φ) := by
        rw [map_sub, ← add_sub_assoc, ← h, add_sub_cancel_right]
      rw [h', neg_sub, add_comm ψ, sub_add_cancel]
    · rintro ⟨s,h⟩
      change (φ,a) = (ψ + -s, b+d s) at h
      change a + d φ = b + d ψ
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [map_add, map_neg]
      abel

/-- The two input triangle laws are evaluated at the common state (0,A).
They follow from the time and gauge prism formulas of Section 3. -/
structure Triangles (d : S →+ A) (u v : S → S × A → ℂ) : Prop where
  conjugate : ∀ s φ a, ∃ c : ℂ, star c * c = 1 ∧
    u s (φ,a) * u φ (0,a) = u (φ+s) (0,a) * c ∧
    v s (-φ,a+d φ) * v φ (0,a) = v (φ+s) (0,a) * star c

def background_mirror (laws : Triangles d u v) :
    Mirror (time d u hu) (gauge d v hv) where
  perm := flip d
  k y := u y.1 (0,y.2) * v y.1 (0,y.2)
  unit y := by
    rw [star_mul, ← mul_assoc, mul_assoc (star (v _ _)), hu, mul_one, hv]
  label _ := rfl
  shift s y := by
    change (-(y.1+s), y.2+0+d (y.1+s)) = (-y.1 + -s, y.2 + d y.1 + d s)
    rw [neg_add, map_add, add_zero, add_assoc]
  triangle s y := by
    obtain ⟨c,hc,ht,hg⟩ := laws.conjugate s y.1 y.2
    change u (y.1+s) (0,y.2+0) * v (y.1+s) (0,y.2+0) =
      u s y * v s (-y.1,y.2+d y.1) * (u y.1 (0,y.2) * v y.1 (0,y.2))
    rw [add_zero]
    symm
    calc
      _ = (u s (y.1,y.2) * u y.1 (0,y.2)) *
          (v s (-y.1,y.2+d y.1) * v y.1 (0,y.2)) := by ring
      _ = _ := by rw [ht, hg, mul_mul_mul_comm, mul_comm c, hc, mul_one]

include sq in
/-- Theorem 3.1 on the entire direct sum, including all background sectors.
The first two conclusions need only the square, as in `background_pair`. -/
theorem dual_operator_algebras (laws : Triangles d u v) :
    let L := time d u hu
    let R := gauge d v hv
    Subalgebra.centralizer ℂ (L.alg : Set (Op (S × A))) = R.alg ∧
    Subalgebra.centralizer ℂ (R.alg : Set (Op (S × A))) = L.alg ∧
    (∀ M ∈ L.alg, star M ∈ L.alg) ∧ (∀ M ∈ R.alg, star M ∈ R.alg) ∧
    ∃! F : L.alg →+ R.alg, IsDuality L R F := by
  have p := background_pair d u v hu hv sq
  exact ⟨p.symm.commutant, p.commutant, p.star_closed, p.symm.star_closed,
    unique_duality p (background_mirror d u v hu hv laws)⟩

end Background
end Braiding.Duality
