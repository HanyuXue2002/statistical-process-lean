import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.SuccPred

/-! The time nerve of an abelian chain complex, in nondegenerate face coordinates. -/
noncomputable section
namespace Braiding.Time

structure Complex where
  W : ℕ → Type
  [group : ∀ k, AddCommGroup (W k)]
  d : ∀ k, W (k+1) →+ W k
  dd : ∀ k x, d k (d (k+1) x) = 0

attribute [instance] Complex.group

abbrev Emb (k s : ℕ) := Fin (k+1) ↪o Fin (s+1)
def del {k : ℕ} (i : Fin (k+2)) : Emb k (k+1) := Fin.succAboveOrderEmb i
def alt {A : Type} [AddCommGroup A] {k : ℕ} (f : Fin k → A) :=
  ∑ i : Fin k, (-1 : ℤ)^i.val • f i

structure Label (C : Complex) (s : ℕ) where
  atFace : ∀ k, Emb k s → C.W k
  compat : ∀ k (e : Emb (k+1) s), C.d k (atFace (k+1) e) =
    alt (fun i => atFace k ((del i).trans e))

namespace Label
variable {C : Complex} {s t : ℕ}

def restrict (x : Label C s) (u : Emb t s) : Label C t where
  atFace k e := x.atFace k (e.trans u)
  compat k e := x.compat k (e.trans u)

def face (i : Fin (s+2)) (x : Label C (s+1)) := x.restrict (del i)

@[ext] theorem ext {x y : Label C s}
    (h : ∀ k e, x.atFace k e = y.atFace k e) : x = y := by
  cases x
  cases y
  congr
  exact funext (fun k => funext (h k))

end Label
end Braiding.Time
