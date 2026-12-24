import Braiding.Descent

/-!
# Restriction to a marked simplex or ball

Restriction to a subcomplex has a right inverse given by extending a table
by zero. This splitting commutes with time, and need not commute with space.
We derive relative exactness, and hence detection, from absolute exactness
on the two complexes. We also give the degree-one dictionary with j(v,z).
-/

noncomputable section

namespace Braiding.Descent
universe u
variable {E F : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (E r s)]
  [∀ r s, AddCommGroup (F r s)]

structure Restriction (D : Tables E) (M : Tables F) where
  res : ∀ r s, E r s →+ F r s
  hres : ∀ r s x, res (r+1) s (D.h r s x) = M.h r s (res r s x)
  vres : ∀ r s x, res r (s+1) (D.v r s x) = M.v r s (res r s x)
  zeroExt : ∀ r s, F r s →+ E r s
  rightInv : ∀ r s x, res r s (zeroExt r s x) = x
  vext : ∀ r s x, D.v r s (zeroExt r s x) = zeroExt r (s+1) (M.v r s x)

namespace Restriction
variable {D : Tables E} {M : Tables F} (R : Restriction D M)

abbrev Rel (r s) := ↥(R.res r s).ker

def relative : Tables R.Rel where
  h r s := ((D.h r s).comp (R.res r s).ker.subtype).codRestrict _ fun x => by
    change R.res (r+1) s (D.h r s x.val) = 0
    rw [R.hres, AddMonoidHom.mem_ker.mp x.property, map_zero]
  v r s := ((D.v r s).comp (R.res r s).ker.subtype).codRestrict _ fun x => by
    change R.res r (s+1) (D.v r s x.val) = 0
    rw [R.vres, AddMonoidHom.mem_ker.mp x.property, map_zero]
  hh r s x := Subtype.ext (D.hh r s x.val)
  vv r s x := Subtype.ext (D.vv r s x.val)
  square r s x := Subtype.ext (D.square r s x.val)

theorem relative_time (ht : D.TimeExact) : R.relative.TimeExact := by
  intro r s x vx
  have h : D.v r (s+1) x.val = 0 := congrArg Subtype.val vx
  obtain ⟨a, ha⟩ := ht r s _ h
  have hz : M.v r s (R.res r s a) = 0 := by
    rw [← R.vres, ha]
    exact x.property
  have rz : R.res r s (a - R.zeroExt r s (R.res r s a)) = 0 := by
    rw [map_sub, R.rightInv, sub_self]
  refine ⟨⟨_, rz⟩, Subtype.ext ?_⟩
  change D.v r s (a - R.zeroExt r s (R.res r s a)) = x.val
  rw [map_sub, R.vext, hz, map_zero, sub_zero, ha]

/-- Equal common variables on both complexes supply injectivity and
surjectivity in spatial degree zero. -/
structure Constants : Prop where
  reflects : ∀ s (x : E 0 s), D.h 0 s x = 0 → R.res 0 s x = 0 → x = 0
  lifts : ∀ s (x : F 0 s), M.h 0 s x = 0 →
    ∃ a, D.h 0 s a = 0 ∧ R.res 0 s a = x

theorem common_variables {K : ℕ → Type u} [∀ s, AddCommGroup (K s)]
    {B : Base K} (A : Augmentation D B) (A' : Augmentation M B)
    (agree : ∀ s x, R.res 0 s (A.pull s x) = A'.pull s x) : R.Constants where
  reflects s x hx rx := by
    obtain ⟨b, rfl⟩ := A.exact0 s x hx
    rw [agree] at rx
    have hb := A'.inj s (rx.trans (map_zero (A'.pull s)).symm)
    rw [hb, map_zero]
  lifts s x hx := by
    obtain ⟨b, rfl⟩ := A'.exact0 s x hx
    exact ⟨A.pull s b, A.closed s b, agree s b⟩

theorem relative_zero (c : R.Constants) (s) (x : R.Rel 0 s)
    (hx : R.relative.h 0 s x = 0) : x = 0 :=
  Subtype.ext (c.reflects s x.val (congrArg Subtype.val hx) x.property)

/-- For detection at p, exactness on the marked part is needed only up to
p−1. There is no demand for exactness at the top degree of a p-simplex. -/
theorem relative_space {p} (hs : D.SpatialExact p) (hm : M.SpatialExact (p-1))
    (c : R.Constants) : R.relative.SpatialExact p := by
  intro r hr s x hx
  have h : D.h (r+1) s x.val = 0 := congrArg Subtype.val hx
  obtain ⟨a, ha⟩ := hs r hr s _ h
  have hz : M.h r s (R.res r s a) = 0 := by
    rw [← R.hres, ha]
    exact x.property
  have correction : ∃ b, D.h r s b = 0 ∧ R.res r s b = R.res r s a := by
    cases r with
    | zero => exact c.lifts s _ hz
    | succ n =>
      obtain ⟨b, hb⟩ := hm n (by omega) s _ hz
      exact ⟨D.h n s (R.zeroExt n s b), D.hh _ _ _, by rw [R.hres, R.rightInv, hb]⟩
  obtain ⟨b, hb, rb⟩ := correction
  have rz : R.res r s (a-b) = 0 := by rw [map_sub, rb, sub_self]
  refine ⟨⟨_, rz⟩, Subtype.ext ?_⟩
  change D.h r s (a-b) = x.val
  rw [map_sub, hb, sub_zero, ha]

/-- The output has zero restriction, not just zero class after restriction. -/
theorem detect {p r} (hs : D.SpatialExact p) (hm : M.SpatialExact (p-1))
    (ht : D.TimeExact) (c : R.Constants) (hr : r < p)
    (j : E (r+1) 1) (hj : D.h (r+1) 1 j = 0) (vj : D.v (r+1) 1 j = 0)
    (zeroOn : R.res (r+1) 1 j = 0) :
    ∃ l : E r 0, R.res r 0 l = 0 ∧ j + D.h r 1 (-(D.v r 0 l)) = 0 := by
  let x : R.Rel (r+1) 1 := ⟨j, zeroOn⟩
  obtain ⟨l, hl⟩ := R.relative.relative_detection (R.relative_space hs hm c)
    (R.relative_time ht) (R.relative_zero c) hr x (Subtype.ext hj) (Subtype.ext vj)
  exact ⟨l.val, l.property, congrArg Subtype.val hl⟩

theorem class_zero_of_restriction {p r} (hs : D.SpatialExact p) (hm : M.SpatialExact (p-1))
    (ht : D.TimeExact) (c : R.Constants) (hr : r < p)
    (j : D.cycles (r+1) 1) (zeroOn : R.res (r+1) 1 j.val = 0) :
    D.cls (r+1) 0 j = 0 := by
  obtain ⟨hj, vj⟩ := D.mem_cycles.mp j.property
  obtain ⟨l, _, hl⟩ := R.detect hs hm ht c hr j.val hj vj zeroOn
  rw [map_neg, ← sub_eq_add_neg] at hl
  exact (D.zero_iff_decoration hs hr j).mpr ⟨l, hl⟩

end Restriction
end Braiding.Descent
