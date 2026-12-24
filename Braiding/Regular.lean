import Braiding.Duality

/-!
# The two regular actions of one transport multiplier

Any normalized U(1)-valued multiplier on the translation groupoid gives
the commuting square and both triangle identities. A common rephasing
of every ket is allowed. No assumption on the commutator of closed
parameters is used. The zero-background slice has labels in the image
of d. The full construction retains all background sectors.
-/

noncomputable section
namespace Braiding.Regular
open Braiding.Duality

variable {S A : Type} [AddCommGroup S] [AddCommGroup A] {d : S →+ A}

/-- Multiplicative convention: c(t,s,a) compares s followed by t with
the move s+t, using the incoming field a. -/
structure Cocycle (d : S →+ A) where
  c : S → S → A → ℂ
  unit : ∀ t s a, star (c t s a) * c t s a = 1
  zero_left : ∀ s a, c 0 s a = 1
  zero_right : ∀ t a, c t 0 a = 1
  assoc : ∀ r t s a, c t s a * c r (s+t) a = c r t (a+d s) * c (t+r) s a

/-- A phase choice for each basis vector, shared by both actions. -/
structure BasisPhase (Y : Type) where
  g : Y → ℂ
  unit : ∀ y, star (g y) * g y = 1

namespace BasisPhase
variable {Y : Type} (b : BasisPhase Y)

instance : One (BasisPhase Y) := ⟨⟨fun _ => 1, by simp⟩⟩

def dress (y z : Y) (w : ℂ) := b.g z * w * star (b.g y)

@[simp] theorem standard (y z : Y) (w : ℂ) : (1 : BasisPhase Y).dress y z w = w := by
  change 1 * w * star (1 : ℂ) = _
  simp

theorem compose (x y z : Y) (w v : ℂ) :
    b.dress y z w * b.dress x y v = b.dress x z (w*v) := by
  unfold dress
  calc
    _ = (star (b.g y) * b.g y) * (b.g z * (w*v) * star (b.g x)) := by ring
    _ = _ := by rw [b.unit, one_mul]

theorem unit_dress (x y : Y) {w : ℂ} (h : star w * w = 1) :
    star (b.dress x y w) * b.dress x y w = 1 := by
  unfold dress
  rw [star_mul, star_mul, star_star]
  calc
    _ = (star (b.g x) * b.g x) * (star (b.g y) * b.g y) * (star w * w) := by ring
    _ = _ := by rw [b.unit, b.unit, h, one_mul, one_mul]

theorem factor (x y : Y) (w v : ℂ) :
    b.dress x y (w*v) = b.dress x y w * v := by unfold dress; ring

theorem identity (x : Y) : b.dress x x 1 = 1 := by
  rw [dress, mul_one, mul_comm, b.unit]

end BasisPhase

namespace Cocycle
variable (m : Cocycle d) (b : BasisPhase (S × A))

def u (s : S) (y : S × A) :=
  b.dress y (y.1+s,y.2) (m.c s y.1 y.2)

def v (s : S) (y : S × A) :=
  b.dress y (y.1-s,y.2+d s) (star (m.c (y.1-s) s y.2))

@[simp] theorem u_regular (s φ : S) (a : A) :
    m.u 1 s (φ,a) = m.c s φ a := BasisPhase.standard _ _ _

@[simp] theorem v_regular (s φ : S) (a : A) :
    m.v 1 s (φ,a) = star (m.c (φ-s) s a) := BasisPhase.standard _ _ _

theorem hu (s : S) (y : S × A) : star (m.u b s y) * m.u b s y = 1 :=
  b.unit_dress _ _ (m.unit _ _ _)

theorem hv (s : S) (y : S × A) : star (m.v b s y) * m.v b s y = 1 := by
  apply b.unit_dress
  rw [star_star, mul_comm, m.unit]

@[simp] theorem u_zero (y : S × A) : m.u b 0 y = 1 := by
  simp [u, m.zero_left, b.identity]

@[simp] theorem v_zero (y : S × A) : m.v b 0 y = 1 := by
  simp [v, m.zero_right, b.identity]

/-- Both identities hold with arbitrary initial matter field and background. -/
theorem time_triangle (t s φ : S) (a : A) :
    m.u b t (φ+s,a) * m.u b s (φ,a) = m.u b (s+t) (φ,a) * m.c t s (a+d φ) := by
  unfold u
  simp only [b.compose]
  rw [← b.factor, add_assoc, mul_comm (m.c t _ _), m.assoc, mul_comm (m.c t _ _)]

theorem gauge_triangle (t s φ : S) (a : A) :
    m.v b t (φ-s,a+d s) * m.v b s (φ,a) =
      m.v b (s+t) (φ,a) * star (m.c t s a) := by
  have h := m.assoc (φ-s-t) t s a
  rw [show t + (φ-s-t) = φ-s by abel] at h
  unfold v
  simp only [b.compose]
  rw [← b.factor, ← star_mul, mul_comm (m.c (φ-s) _ _), ← h,
    sub_sub, map_add, add_assoc, star_mul]

/-- The two ways around the square agree on the nose. -/
theorem square_phase (t s φ : S) (a : A) :
    m.u b t (φ-s,a+d s) * m.v b s (φ,a) = m.v b s (φ+t,a) * m.u b t (φ,a) := by
  have h := m.assoc t (φ-s) s a
  rw [show s + (φ-s) = φ by abel] at h
  unfold u v
  simp only [b.compose]
  rw [show φ+t-s = φ-s+t by abel]
  apply congrArg (b.dress (φ,a) (φ-s+t,a+d s))
  calc
    _ = (m.c t (φ-s) (a+d s) * m.c (φ-s+t) s a) *
        star (m.c (φ-s+t) s a) * star (m.c (φ-s) s a) := by
      rw [mul_assoc (m.c t _ _) (m.c _ _ _) (star _), mul_comm (m.c (φ-s+t) _ _),
        m.unit, mul_one]
    _ = (star (m.c (φ-s) s a) * m.c (φ-s) s a) *
        (star (m.c (φ-s+t) s a) * m.c t φ a) := by rw [← h]; ring
    _ = _ := by rw [m.unit, one_mul]

theorem triangles : Triangles d (m.u b) (m.v b) := by
  constructor
  intro s φ a
  refine ⟨m.c s φ a,m.unit _ _ _,?_,?_⟩
  · simpa only [zero_add, map_zero, add_zero] using m.time_triangle b s φ 0 a
  · simpa only [zero_sub] using m.gauge_triangle b s φ 0 a

end Cocycle


/-- A commuting square on weighted arrows is a matrix commutation law. -/
private theorem op_square {Y I J P Q : Type} [Fintype Y] [DecidableEq Y] [Fintype I] [Fintype J]
    (U : Moves Y I P) (V : Moves Y J Q) (s : I) (t : J)
    (hs : ∀ y, U.shift s (V.shift t y) = V.shift t (U.shift s y))
    (hp : ∀ y, U.phase s (V.shift t y) * V.phase t y =
               V.phase t (U.shift s y) * U.phase s y) :
    U.op s * V.op t = V.op t * U.op s := by
  ext i j
  rw [V.mul_op, U.mul_op, U.op_apply, V.op_apply, hs]
  split
  · exact hp j
  · rw [zero_mul, zero_mul]

namespace Cocycle
variable (m : Cocycle d) (b : BasisPhase (S × A))
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

def U := time d (m.u b) (m.hu b)
def Tneg := gauge d (m.v b) (m.hv b)

theorem square (t s : S) : (m.U b).op t * (m.Tneg b).op s =
    (m.Tneg b).op s * (m.U b).op t := by
  apply op_square
  · intro y
    change (y + (-s,d s)) + (t,0) = y + (t,0) + (-s,d s)
    rw [add_right_comm]
  · rintro ⟨φ,a⟩
    change m.u b t (φ + -s,a+d s) * m.v b s (φ,a) =
      m.v b s (φ+t,a+0) * m.u b t (φ,a)
    rw [add_zero, ← sub_eq_add_neg]
    exact m.square_phase b t s φ a

/-- Theorem 3.1 for an arbitrary normalized groupoid multiplier, with
all covariance and triangle laws derived above. -/
theorem dual_operator_algebras :
    let L := m.U b
    let R := m.Tneg b
    Subalgebra.centralizer ℂ (L.alg : Set (Op (S × A))) = R.alg ∧
    Subalgebra.centralizer ℂ (R.alg : Set (Op (S × A))) = L.alg ∧
    (∀ M ∈ L.alg, star M ∈ L.alg) ∧ (∀ M ∈ R.alg, star M ∈ R.alg) ∧
    ∃! F : L.alg →+ R.alg, IsDuality L R F :=
  Duality.dual_operator_algebras d (m.u b) (m.v b) (m.hu b) (m.hv b)
    (m.square b) (m.triangles b)

omit [Fintype A] [DecidableEq A]

/-- On A = 0 a closed parameter z gives T(z), indexed by −z in Tneg. -/
def U₀ := matter d (fun s φ => m.u b s (φ,0)) (fun s φ => m.hu b s (φ,0))
def S₀ := symmetries d (fun z φ => m.v b (-z.val) (φ,0)) (fun z φ => m.hv b (-z.val) (φ,0))

theorem square_zero [Fintype d.ker] (s : S) (z : d.ker) :
    (m.U₀ b).op s * (m.S₀ b).op z = (m.S₀ b).op z * (m.U₀ b).op s := by
  apply op_square
  · intro y
    exact add_right_comm y z.val s
  · intro φ
    change m.u b s (φ+z.val,0) * m.v b (-z.val) (φ,0) =
      m.v b (-z.val) (φ+s,0) * m.u b s (φ,0)
    have hz : d z.val = 0 := z.property
    simpa only [map_neg, hz, neg_zero, zero_add, sub_neg_eq_add] using
      m.square_phase b s (-z.val) φ 0

/-- Theorem 2.1 in the zero-background sector, without an independent
assumption on symmetry matrices. -/
theorem elementary_hopping_algebra [Fintype d.ker] :
    (∀ M : Op S, (∀ z, (m.S₀ b).op z * M = M * (m.S₀ b).op z) ↔
      ∃! f, (m.U₀ b).expand f = M) ∧
    (Subalgebra.centralizer ℂ ((m.U₀ b).alg : Set (Op S))).toSubmodule =
      Submodule.span ℂ (Set.range (m.S₀ b).op) :=
  Duality.elementary_hopping_algebra d
    (fun s φ => m.u b s (φ,0)) (fun z φ => m.v b (-z.val) (φ,0))
    (fun s φ => m.hu b s (φ,0)) (fun z φ => m.hv b (-z.val) (φ,0))
    (m.square_zero b)

end Cocycle
end Braiding.Regular
