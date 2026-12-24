import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Local transport and relative detection

`E r s` denotes spatial degree r and time degree s. The model in descent.tex uses
tables with values in Q_m on the resolved labels R_σ[s], h = d_X and v = d_t.
The relative model uses tables vanishing on the prescribed subcomplex.
The two differentials **commute**. No division by group orders is used.

Geometric inputs are separated from the algebra. `SpatialExact` is the positive
degree exactness obtained by decomposing independent labels over links.
`TimeExact` is positive degree exactness on nonempty faces, from contractible
time components. Neither hypothesis asks for a classification or a detection map.
-/

noncomputable section

namespace Braiding.Descent

universe u

/-- Two commuting coboundaries on tables. -/
structure Tables (E : ℕ → ℕ → Type u) [∀ r s, AddCommGroup (E r s)] where
  h : ∀ r s, E r s →+ E (r+1) s
  v : ∀ r s, E r s →+ E r (s+1)
  hh : ∀ r s x, h (r+1) s (h r s x) = 0
  vv : ∀ r s x, v r (s+1) (v r s x) = 0
  square : ∀ r s x, h r (s+1) (v r s x) = v (r+1) s (h r s x)

variable {E : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (E r s)]

namespace Tables

variable (D : Tables E)

/-- Exact in spatial degrees 1,...,p (no assumption above p). -/
def SpatialExact (p : ℕ) : Prop :=
  ∀ r, r < p → ∀ s (x : E (r+1) s), D.h (r+1) s x = 0 → ∃ a, D.h r s a = x

/-- Every positive degree time cocycle is a time coboundary. -/
def TimeExact : Prop :=
  ∀ r s (x : E r (s+1)), D.v r (s+1) x = 0 → ∃ a, D.v r s a = x

/-- In time degree one these are conserved local flows satisfying the group law. -/
def cycles (r s : ℕ) : AddSubgroup (E r s) :=
  (D.h r s).ker ⊓ (D.v r s).ker

theorem mem_cycles {r s} {x : E r s} :
    x ∈ D.cycles r s ↔ D.h r s x = 0 ∧ D.v r s x = 0 := Iff.rfl

/-- The change of a conserved table by a time coboundary. -/
def bd (r s : ℕ) : (D.h r s).ker →+ D.cycles r (s+1) :=
  ((D.v r s).comp (D.h r s).ker.subtype).codRestrict _ fun x => by
    change D.h r (s+1) (D.v r s x.val) = 0 ∧ D.v r (s+1) (D.v r s x.val) = 0
    exact ⟨by rw [D.square, AddMonoidHom.mem_ker.mp x.property, map_zero], D.vv _ _ _⟩

/-- H^(s+1) of the time complex of spatial r-cocycles. -/
abbrev Classes (r s : ℕ) := D.cycles r (s+1) ⧸ (D.bd r s).range

def cls (r s : ℕ) : D.cycles r (s+1) →+ D.Classes r s :=
  QuotientAddGroup.mk' _

theorem cls_surjective (r s) : Function.Surjective (D.cls r s) :=
  QuotientAddGroup.mk'_surjective _

theorem cls_zero {r s} (x : D.cycles r (s+1)) :
    D.cls r s x = 0 ↔ ∃ a : E r s, D.h r s a = 0 ∧ D.v r s a = x.val := by
  change (x : D.Classes r s) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.property, congrArg Subtype.val ha⟩
  · rintro ⟨a, h, v⟩
    exact ⟨⟨a, h⟩, Subtype.ext v⟩

/-- The manuscript adds h(λ(v) − λ(v+z)) = −h v λ.
Thus cancellation of x means x = h v λ, with no extra sign. -/
theorem zero_iff_decoration {p r : ℕ} (hs : D.SpatialExact p) (hr : r < p)
    (x : D.cycles (r+1) 1) :
    D.cls (r+1) 0 x = 0 ↔ ∃ l : E r 0, x.val - D.h r 1 (D.v r 0 l) = 0 := by
  rw [D.cls_zero]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨l, hl⟩ := hs r hr 0 a ha
    exact ⟨l, by rw [D.square, hl, he, sub_self]⟩
  · rintro ⟨l, hl⟩
    exact ⟨D.h r 0 l, D.hh _ _ _, by rw [← D.square, ← sub_eq_zero.mp hl]⟩

/-- A primitive a of a spatially closed, time-closed table. Both h a and v a
are joint cycles. Comparing the two surjections from this group implements
the connecting isomorphism without choosing a splitting. -/
def bridges (r s : ℕ) : AddSubgroup (E r (s+1)) :=
  ((D.h r (s+2)).comp (D.v r (s+1))).ker

def horizontal (r s : ℕ) : D.bridges r s →+ D.cycles (r+1) (s+1) :=
  ((D.h r (s+1)).comp (D.bridges r s).subtype).codRestrict _ fun a =>
    ⟨D.hh _ _ _, by
      change D.v (r+1) (s+1) (D.h r (s+1) a.val) = 0
      rw [← D.square]
      exact a.property⟩

def vertical (r s : ℕ) : D.bridges r s →+ D.cycles r (s+2) :=
  ((D.v r (s+1)).comp (D.bridges r s).subtype).codRestrict _ fun a =>
    ⟨a.property, D.vv _ _ _⟩

def leftClass (r s : ℕ) : D.bridges r s →+ D.Classes (r+1) s :=
  (D.cls (r+1) s).comp (D.horizontal r s)

def rightClass (r s : ℕ) : D.bridges r s →+ D.Classes r (s+1) :=
  (D.cls r (s+1)).comp (D.vertical r s)

theorem leftSurj {p r} (hs : D.SpatialExact p) (hr : r < p) (s) :
    Function.Surjective (D.leftClass r s) := by
  intro x
  obtain ⟨j, rfl⟩ := D.cls_surjective _ _ x
  obtain ⟨hj, vj⟩ := D.mem_cycles.mp j.property
  obtain ⟨a, ha⟩ := hs r hr (s+1) _ hj
  have h : D.h r (s+2) (D.v r (s+1) a) = 0 := by rw [D.square, ha, vj]
  exact ⟨⟨a, h⟩, congrArg (D.cls (r+1) s) (Subtype.ext ha)⟩

theorem rightSurj (ht : D.TimeExact) (r s) :
    Function.Surjective (D.rightClass r s) := by
  intro x
  obtain ⟨j, rfl⟩ := D.cls_surjective _ _ x
  obtain ⟨hj, vj⟩ := D.mem_cycles.mp j.property
  obtain ⟨a, ha⟩ := ht r (s+1) _ vj
  have h : D.h r (s+2) (D.v r (s+1) a) = 0 := by rw [ha, hj]
  exact ⟨⟨a, h⟩, congrArg (D.cls r (s+1)) (Subtype.ext ha)⟩

theorem sameKernel {p r} (hs : D.SpatialExact p) (hr : r < p)
    (ht : D.TimeExact) (s) :
    (D.leftClass r s).ker = (D.rightClass r s).ker := by
  ext a
  change D.cls (r+1) s (D.horizontal r s a) = 0 ↔
    D.cls r (s+1) (D.vertical r s a) = 0
  rw [D.cls_zero, D.cls_zero]
  change (∃ b, D.h (r+1) s b = 0 ∧ D.v (r+1) s b = D.h r (s+1) a.val) ↔
    ∃ b, D.h r (s+1) b = 0 ∧ D.v r (s+1) b = D.v r (s+1) a.val
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨c, hc⟩ := hs r hr s b hb
    exact ⟨a.val - D.v r s c, by rw [map_sub, D.square, hc, he, sub_self],
      by rw [map_sub, D.vv, sub_zero]⟩
  · rintro ⟨b, hb, he⟩
    obtain ⟨c, hc⟩ := ht r s (a.val - b) (by rw [map_sub, he, sub_self])
    exact ⟨D.h r s c, D.hh _ _ _, by rw [← D.square, hc, map_sub, hb, sub_zero]⟩

/-- A dimension shift [h a] ↦ [v a]. -/
def shift {p r} (hs : D.SpatialExact p) (hr : r < p) (ht : D.TimeExact) (s) :
    D.Classes (r+1) s ≃+ D.Classes r (s+1) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (D.leftSurj hs hr s)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (D.sameKernel hs hr ht s)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (D.rightSurj ht r s)))

theorem shift_apply {p r} (hs : D.SpatialExact p) (hr : r < p) (ht : D.TimeExact)
    (s) (a : D.bridges r s) :
    D.shift hs hr ht s (D.leftClass r s a) = D.rightClass r s a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (D.leftSurj hs hr s)
  have he : e.symm (D.leftClass r s a) = ↑a := e.symm_apply_apply (↑a)
  simp only [shift, AddEquiv.trans_apply]
  rw [he]
  rfl

/-- Iterate the shifts to get from spatial degree p to degree zero.
The time degree increases from s+1 to p+s+1. -/
def descend {p} (hs : D.SpatialExact p) (ht : D.TimeExact) (r) (hr : r ≤ p) (s) :
    D.Classes r s ≃+ D.Classes 0 (r+s) := by
  induction r generalizing s with
  | zero =>
    rw [Nat.zero_add]
  | succ r ih =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact (D.shift hs hr ht s).trans (ih (Nat.le_of_succ_le hr) (s+1))

/-- Relative elimination: if tables vanish on a prescribed subcomplex and
the resulting spatial rows are exact in degrees 0,...,p, a jointly closed
table is a mixed coboundary *in the same relative complex*. -/
theorem relative_elimination {p} (hs : D.SpatialExact p) (ht : D.TimeExact)
    (h0 : ∀ s (x : E 0 s), D.h 0 s x = 0 → x = 0)
    {r s} (hr : r < p) (x : E (r+1) (s+1))
    (hx : D.h (r+1) (s+1) x = 0) (vx : D.v (r+1) (s+1) x = 0) :
    ∃ l : E r s, D.h r (s+1) (D.v r s l) = x := by
  let j : D.cycles (r+1) (s+1) := ⟨x, hx, vx⟩
  let e := D.descend hs ht (r+1) hr s
  have hz : D.cls (r+1) s j = 0 := by
    apply e.injective
    rw [map_zero]
    obtain ⟨a, ha⟩ := D.cls_surjective _ _ (e (D.cls (r+1) s j))
    have az : a = 0 := Subtype.ext (h0 _ a.val (D.mem_cycles.mp a.property).1)
    rw [← ha, az, map_zero]
  obtain ⟨a, ha, va⟩ := (D.cls_zero j).mp hz
  obtain ⟨l, hl⟩ := hs r hr s a ha
  exact ⟨l, by rw [D.square, hl]; exact va⟩

/-- Relative detection in the manuscript's sign convention. For relative
tables the output l is zero on the marked simplex/ball, including its faces. -/
theorem relative_detection {p} (hs : D.SpatialExact p) (ht : D.TimeExact)
    (h0 : ∀ s (x : E 0 s), D.h 0 s x = 0 → x = 0)
    {r} (hr : r < p) (j : E (r+1) 1)
    (hj : D.h (r+1) 1 j = 0) (vj : D.v (r+1) 1 j = 0) :
    ∃ l : E r 0, j + D.h r 1 (-(D.v r 0 l)) = 0 := by
  obtain ⟨l, hl⟩ := D.relative_elimination hs ht h0 hr j hj vj
  exact ⟨l, by rw [map_neg, hl, add_neg_cancel]⟩

/-- Also handles time degree zero in the induction that removes closed label
constraints. The primitive is time-closed, so it descends along the fibers. -/
theorem relative_primitive {p} (hs : D.SpatialExact p) (ht : D.TimeExact)
    (h0 : ∀ s (x : E 0 s), D.h 0 s x = 0 → x = 0)
    {r s} (hr : r < p) (x : E (r+1) s)
    (hx : D.h (r+1) s x = 0) (vx : D.v (r+1) s x = 0) :
    ∃ a : E r s, D.h r s a = x ∧ D.v r s a = 0 := by
  obtain ⟨a, ha⟩ := hs r hr s x hx
  have h : D.h r (s+1) (D.v r s a) = 0 := by rw [D.square, ha, vx]
  cases r with
  | zero => exact ⟨a, ha, h0 _ _ h⟩
  | succ r =>
    obtain ⟨l, hl⟩ := D.relative_elimination hs ht h0
      (Nat.lt_trans (Nat.lt_succ_self r) hr) _ h (D.vv _ _ _)
    exact ⟨a - D.h r s l, by rw [map_sub, D.hh, ha, sub_zero],
      by rw [map_sub, ← D.square, hl, sub_self]⟩

end Tables

/-- A cochain model for the common variable, e.g.
K s = (Z^q(Δ^s; G) → Q_m), with its alternating face differential. -/
structure Base (K : ℕ → Type u) [∀ s, AddCommGroup (K s)] where
  d : ∀ s, K s →+ K (s+1)
  dd : ∀ s x, d (s+1) (d s x) = 0

variable {K : ℕ → Type u} [∀ s, AddCommGroup (K s)]

namespace Base
variable (B : Base K)

def bd (s) : K s →+ (B.d (s+1)).ker :=
  (B.d s).codRestrict _ (B.dd s)

/-- Ordinary cocycles modulo coboundaries in degree s+1. -/
abbrev Cohomology (s) := (B.d (s+1)).ker ⧸ (B.bd s).range
end Base

/-- The geometric identification of spatially constant local functions with
the functions on the common variable. -/
structure Augmentation (D : Tables E) (B : Base K) where
  pull : ∀ s, K s →+ E 0 s
  inj : ∀ s, Function.Injective (pull s)
  closed : ∀ s x, D.h 0 s (pull s x) = 0
  exact0 : ∀ s (x : E 0 s), D.h 0 s x = 0 → ∃ y, pull s y = x
  commute : ∀ s x, D.v 0 s (pull s x) = pull (s+1) (B.d s x)

namespace Augmentation

variable {D : Tables E} {B : Base K} (A : Augmentation D B)

def pullCycle (s) : (B.d (s+1)).ker →+ D.cycles 0 (s+1) :=
  ((A.pull (s+1)).comp (B.d (s+1)).ker.subtype).codRestrict _ fun x =>
    ⟨A.closed _ _, by
      change D.v 0 (s+1) (A.pull (s+1) x.val) = 0
      rw [A.commute, AddMonoidHom.mem_ker.mp x.property, map_zero]⟩

def pullClass (s) : (B.d (s+1)).ker →+ D.Classes 0 s :=
  (D.cls 0 s).comp (A.pullCycle s)

theorem pullSurj (s) : Function.Surjective (A.pullClass s) := by
  intro x
  obtain ⟨a, rfl⟩ := D.cls_surjective _ _ x
  obtain ⟨ha, va⟩ := D.mem_cycles.mp a.property
  obtain ⟨b, hb⟩ := A.exact0 _ _ ha
  have vb : B.d (s+1) b = 0 := by
    apply A.inj (s+2)
    rw [← A.commute, hb, va, map_zero]
  exact ⟨⟨b, vb⟩, congrArg (D.cls 0 s) (Subtype.ext hb)⟩

theorem pullKernel (s) : (B.bd s).range = (A.pullClass s).ker := by
  ext b
  change b ∈ (B.bd s).range ↔ D.cls 0 s (A.pullCycle s b) = 0
  rw [D.cls_zero, AddMonoidHom.mem_range]
  change _ ↔ ∃ a, D.h 0 s a = 0 ∧ D.v 0 s a = A.pull (s+1) b.val
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨A.pull s c, A.closed s c, A.commute s c⟩
  · rintro ⟨a, ha, va⟩
    obtain ⟨c, rfl⟩ := A.exact0 s _ ha
    rw [A.commute] at va
    exact ⟨c, Subtype.ext (A.inj _ va)⟩

def baseEquiv (s) : B.Cohomology s ≃+ D.Classes 0 s :=
  (QuotientAddGroup.quotientAddEquivOfEq (A.pullKernel s)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (A.pullSurj s))

/-- Classification, p = d−m. The left group is H^(p+1) of the given common
variable complex. The right is the group of jointly closed flow tables modulo
time coboundaries of spatial cocycles. `Tables.zero_iff_decoration` identifies
those coboundaries with the actual decorations for p > 0. -/
def classification (A : Augmentation D B) {p} (hs : D.SpatialExact p)
    (ht : D.TimeExact) : B.Cohomology p ≃+ D.Classes p 0 :=
  (A.baseEquiv p).trans (D.descend hs ht p (Nat.le_refl p) 0).symm

end Augmentation
end Braiding.Descent

#print axioms Braiding.Descent.Augmentation.classification
#print axioms Braiding.Descent.Tables.relative_detection
