import Braiding.TimeFree

/-! A local observation need not be a chain map. Equality of observations
only has to be preserved by the additive operations and the differential. -/

noncomputable section
namespace Braiding.Time.Free
variable {C : Complex} {s : ℕ}

structure Stable (C : Complex) (P : ∀ k, C.W k → C.W k → Prop) : Prop where
  zero : ∀ k, P k 0 0
  add : ∀ k {a b c d}, P k a b → P k c d → P k (a+c) (b+d)
  neg : ∀ k {a b}, P k a b → P k (-a) (-b)
  deriv : ∀ k {a b}, P (k+1) a b → P k (C.d k a) (C.d k b)

namespace Stable
variable {P : ∀ k, C.W k → C.W k → Prop} (L : Stable C P)

include L

theorem alternating (k) {n : ℕ} (f g : Fin n → C.W k)
    (h : ∀ i, P k (f i) (g i)) : P k (alt f) (alt g) := by
  induction n with
  | zero => simpa [alt] using L.zero k
  | succ n ih =>
    rw [alt_succ, alt_succ g, sub_eq_add_neg, sub_eq_add_neg]
    exact L.add k (h 0) (L.neg k (ih _ _ (fun i => h i.succ)))

/-- All observations agree iff the independent coordinates agree.
The relation need not be a priori reflexive or transitive. -/
theorem all_iff (x y : Label C s) :
    (∀ k e, P k (x.atFace k e) (y.atFace k e)) ↔
      (∀ k (e : Based k s), P k (coordinates x k e) (coordinates y k e)) := by
  constructor
  · exact fun h k e => h k e.val
  · intro h k e
    by_cases he : e 0 = 0
    · exact h k ⟨e,he⟩
    · have hx := at_opposite x (cone e he)
      have hy := at_opposite y (cone e he)
      rw [opposite_cone] at hx hy
      rw [hx, hy, fromCone, fromCone]
      exact L.add k (L.deriv k (h _ _)) (L.alternating _ _ _ (fun i => h _ _))

end Stable
end Braiding.Time.Free

#print axioms Braiding.Time.Free.Stable.all_iff
