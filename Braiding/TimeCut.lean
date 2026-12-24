import Braiding.TimeSpace
import Braiding.TimeFreeRelation

/-!
# Spatial cuts of the resolved time labels

Only the based time faces are cut. The other faces are recomputed by the
cone formula. Cutting every face independently need not preserve the label
equations, because a cut need not commute with the chain differential.
-/

noncomputable section
namespace Braiding.Time.View

variable {V : Type} [LinearOrder V] [Fintype V] {C : Complex}

structure Caps (R : View C V) where
  cap : ∀ k, Finset V → C.W k → C.W k
  full : ∀ k u, cap k Finset.univ u = u
  inter : ∀ k I J u, cap k I (cap k J u) = cap k (I ∩ J) u
  same : ∀ k I u v, R.sees k I u v ↔ cap k I u = cap k I v
  zero : ∀ k I, R.sees k I 0 0
  add : ∀ k I {a b c d}, R.sees k I a b → R.sees k I c d → R.sees k I (a+c) (b+d)
  neg : ∀ k I {a b}, R.sees k I a b → R.sees k I (-a) (-b)
  deriv : ∀ k I {a b}, R.sees (k+1) I a b → R.sees k I (C.d k a) (C.d k b)

namespace Caps
variable {R : View C V} (K : R.Caps) {s : ℕ}

include K in
theorem stable (I : Finset V) : Free.Stable C (fun k => R.sees k I) where
  zero k := K.zero k I
  add k := K.add k I
  neg k := K.neg k I
  deriv k := K.deriv k I

include K in
theorem based_same (I : Finset V) (x y : Label C s) :
    R.Same I x y ↔ ∀ k (e : Free.Based k s),
      R.sees k I (Free.coordinates x k e) (Free.coordinates y k e) :=
  (K.stable I).all_iff x y

def keep (I : Finset V) (x : Label C s) : Label C s :=
  Free.build (fun k e => K.cap k I (Free.coordinates x k e))

@[simp] theorem keep_coordinates (I : Finset V) (x : Label C s) (k)
    (e : Free.Based k s) :
    Free.coordinates (K.keep I x) k e = K.cap k I (Free.coordinates x k e) := by
  rw [keep, Free.coordinates_build]

theorem keep_full (x : Label C s) : K.keep Finset.univ x = x := by
  apply (Free.equiv C s).injective
  funext k e
  exact (K.keep_coordinates _ x k e).trans (K.full _ _)

theorem keep_inter (I J : Finset V) (x : Label C s) :
    K.keep I (K.keep J x) = K.keep (I ∩ J) x := by
  apply (Free.equiv C s).injective
  funext k e
  change Free.coordinates (K.keep I (K.keep J x)) k e =
    Free.coordinates (K.keep (I ∩ J) x) k e
  rw [keep_coordinates, keep_coordinates, keep_coordinates, K.inter]

theorem keep_same (I : Finset V) (x y : Label C s) :
    R.Same I x y ↔ K.keep I x = K.keep I y := by
  rw [K.based_same]
  constructor
  · intro h
    apply (Free.equiv C s).injective
    funext k e
    change Free.coordinates (K.keep I x) k e = Free.coordinates (K.keep I y) k e
    rw [keep_coordinates, keep_coordinates]
    exact (K.same k I _ _).mp (h k e)
  · intro h k e
    apply (K.same k I _ _).mpr
    rw [← K.keep_coordinates, ← K.keep_coordinates, h]

def cut (s : ℕ) : R.Cut s where
  keep := K.keep
  full := K.keep_full
  inter := K.keep_inter
  same := K.keep_same

end Caps
end Braiding.Time.View

#print axioms Braiding.Time.View.Caps.cut
