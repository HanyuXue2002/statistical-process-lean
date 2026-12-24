import Braiding.TimeAlt
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel

/-! Ordered joins of a time face with a spatial face, including the two
augmented ends. All differentials here are on ordered vertex lists. -/
noncomputable section
namespace Braiding.Time.Join
variable {T V G : Type} [AddCommGroup G]

def D : (List T → G) → List T → G
  | _, [] => 0
  | f, x :: xs => f xs - D (fun l => f (x::l)) xs

def Good (q : ℕ) (A : List T → List V → G) (t : List T) (v : List V) : Prop :=
  ∀ a : List T, a.Sublist t → ∀ b : List V, b.Sublist v → a.length+b.length=q+2 →
    D (fun l => A l b) a + (-1:ℤ)^a.length • D (fun l => A a l) b = 0

def orient : ℕ → ℤ
  | 0 => -1
  | i+1 => (-1:ℤ)^(i+1) * orient i

theorem orient_sq (n : ℕ) : orient n * orient n = 1 := by
  induction n with
  | zero => simp [orient]
  | succ n ih =>
    rw [orient, mul_mul_mul_comm, ih, ← mul_pow]
    simp

theorem D_map (f : List V → G) (u : T → V) (t : List T) :
    D f (t.map u) = D (fun a => f (a.map u)) t := by
  induction t generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,D,D,ih]; rfl

theorem D_append (f : List T → G) (t v : List T) :
    D f (t ++ v) = D (fun a => f (a ++ v)) t +
      (-1:ℤ)^t.length • D (fun b => f (t ++ b)) v := by
  induction t generalizing f with
  | nil => simp [D]
  | cons x xs ih =>
    rw [List.cons_append,D,D,ih,List.length_cons,pow_succ,mul_neg_one,neg_zsmul]
    simp only [List.cons_append]
    abel

theorem D_ofFn {k : ℕ} (f : List T → G) (x : Fin (k+1) → T) :
    D f (List.ofFn x) =
      alt (fun i : Fin (k+1) => f (List.ofFn fun j => x (i.succAbove j))) := by
  induction k generalizing f with
  | zero => simp [List.ofFn_succ, D, alt]
  | succ k ih =>
    rw [List.ofFn_succ (f:=x),D,ih,alt_succ (fun i : Fin (k+2) =>
      f (List.ofFn fun j => x (i.succAbove j)))]
    simp only [Fin.zero_succAbove]
    congr 1
    apply congrArg alt
    funext i
    rw [List.ofFn_succ (f:=fun j => x (i.succ.succAbove j))]
    simp

end Braiding.Time.Join
