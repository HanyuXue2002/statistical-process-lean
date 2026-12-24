import Braiding.JoinEvalWord
import Braiding.JoinBasic

/-! The alternating coboundary of the evaluation on an ordered join
splits into the time and space coboundaries with the join orientation.
The formula applies also when one of the two factors is empty. -/
noncomputable section
namespace Braiding.Time.Join

variable {T V G Q : Type} [AddCommGroup G] [AddCommGroup Q] {q p : ℕ}

theorem D_merged (F : List (T ⊕ V) → G) (t : List T) (v : List V) :
    D F (merged t v) =
      D (fun a => F (merged a v)) t +
      (-1:ℤ)^t.length • D (fun b => F (merged t b)) v := by
  rw [merged,D_append,D_map,D_map,List.length_map]
  rfl

theorem merged_closed (A : List T → List V → G) (t : List T) (v : List V)
    (h : Good q A t v) (xs : List (T ⊕ V)) (sub : xs.Sublist (merged t v))
    (len : xs.length = q+2) : D (splitValue A) xs = 0 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := sub_merged sub
  rw [D_merged]
  simp only [splitValue_merged]
  exact h a ha b hb (by simpa [merged] using len)

/-- Pulling a closed q-field back along any word gives an EM simplex.
The hypotheses are only on the ordered sublists used in the pullback. -/
def simplex (F : List T → G) (w : Fin (p+1) → T)
    (h : ∀ ys : List T, ys.Sublist (List.ofFn w) → ys.length = q+2 → D F ys = 0) :
    EM G q p where
  z e := F (List.ofFn (fun i => w (e i)))
  closed e := by
    have he := h _ (subword w e) List.length_ofFn
    rw [D_ofFn] at he
    exact he

theorem evaluate_differential (F : List T → G) (ν : EM G q p → Q)
    (w : Fin (p+2) → T)
    (h : ∀ ys : List T, ys.Sublist (List.ofFn w) → ys.length = q+2 → D F ys = 0) :
    D (evaluate F ν) (List.ofFn w) =
      EM.differential G Q q p ν (simplex F w h) := by
  rw [D_ofFn]
  change _ = alt (fun i => ν ((simplex F w h).face i))
  apply congrArg alt
  funext i
  exact evaluate_ofFn F ν _ _ (fun e => rfl)

theorem evaluate_closed (F : List T → G) (ν : EM G q p → Q)
    (hν : EM.differential G Q q p ν = 0) (xs : List T)
    (h : ∀ ys : List T, ys.Sublist xs → ys.length = q+2 → D F ys = 0)
    (len : xs.length = p+2) : D (evaluate F ν) xs = 0 := by
  let w := word xs len
  have hw : List.ofFn w = xs := word_spec xs len
  have h' : ∀ ys : List T, ys.Sublist (List.ofFn w) → ys.length = q+2 → D F ys = 0 := by
    rw [hw]
    exact h
  rw [← hw,evaluate_differential F ν w h',hν]
  rfl

theorem eval_closed (A : List T → List V → G) (ν : EM G q p → Q)
    (hν : EM.differential G Q q p ν = 0) (t : List T) (v : List V)
    (h : Good q A t v) (len : t.length + v.length = p+2) :
    D (fun a => eval A ν a v) t +
      (-1:ℤ)^t.length • D (fun b => eval A ν t b) v = 0 := by
  have e := evaluate_closed (splitValue A) ν hν (merged t v)
    (merged_closed A t v h) (by simpa [merged] using len)
  rw [D_merged] at e
  exact e

end Braiding.Time.Join

#print axioms Braiding.Time.Join.eval_closed
#print axioms Braiding.Time.Join.eval_congr
#print axioms Braiding.Time.Join.eval_ofFn
