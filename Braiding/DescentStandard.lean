import Braiding.DescentFlow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Identification of a standard prism representative

The comparison below is on representatives. It uses only bidegree components
of Stokes' formula. It does not assume that the classification map agrees
with an intended answer in cohomology. The coefficients may be any additive
abelian group. The signed version records the product of all orientation signs.
-/

noncomputable section
namespace Braiding.Descent
universe u
variable {E : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (E r s)]
variable {K : ℕ → Type u} [∀ s, AddCommGroup (K s)]
variable {D : Tables E} {B : Base K}

namespace Tables
variable (D : Tables E)

/-- Transport only the output degree of an additive equivalence. -/
private theorem transport_apply {r s t t' : ℕ} (h : t = t')
    (e : D.Classes r s ≃+ D.Classes 0 t') (x : D.Classes r s) :
    HEq ((Eq.mpr (congrArg (fun n => D.Classes r s ≃+ D.Classes 0 n) h) e) x) (e x) := by
  cases h
  rfl

theorem descend_zero {p} (hs : D.SpatialExact p) (ht : D.TimeExact) (s)
    (x : D.Classes 0 s) :
    HEq (D.descend hs ht 0 (Nat.zero_le p) s x) x :=
  D.transport_apply (r:=0) (s:=s) (Nat.zero_add s) (AddEquiv.refl _) x

theorem descend_succ {p r} (hs : D.SpatialExact p) (ht : D.TimeExact)
    (hr : r+1 ≤ p) (s) (x : D.Classes (r+1) s) :
    HEq (D.descend hs ht (r+1) hr s x)
      (D.descend hs ht r (Nat.le_of_succ_le hr) (s+1) (D.shift hs hr ht s x)) :=
  D.transport_apply (r:=r+1) (s:=s) (Nat.succ_add r s)
    ((D.shift hs hr ht s).trans (D.descend hs ht r (Nat.le_of_succ_le hr) (s+1))) x

/-- A chain of prism components. At a step the time derivative of the
current component is the spatial derivative of the next one. At spatial
degree zero its time derivative is the pullback of the common cocycle. -/
inductive Stokes {n : ℕ} (top : E 0 (n+1)) : ∀ {r s : ℕ}, E r s → Prop
  | finish {a : E 0 n} : D.v 0 n a = top → Stokes top a
  | step {r s} {a : E (r+1) s} {b : E r (s+1)} :
      D.v (r+1) s a = D.h r (s+1) b → Stokes top b → Stokes top a

variable {D}

theorem Stokes.closed {n r s} {top : E 0 (n+1)} {a : E r s}
    (chain : D.Stokes top a) (h : D.h 0 (n+1) top = 0) :
    D.h r (s+1) (D.v r s a) = 0 := by
  cases chain with
  | finish e => rw [e, h]
  | step e _ => rw [e, D.hh]

theorem Stokes.descend {n r s p} {a : E r s} (y : D.cycles 0 (n+1))
    (chain : D.Stokes y.val a) (hs : D.SpatialExact p) (ht : D.TimeExact)
    (hr : r ≤ p) (x : D.cycles r (s+1)) (hx : x.val = D.v r s a) :
    HEq (D.descend hs ht r hr s (D.cls r s x)) (D.cls 0 n y) := by
  induction chain with
  | finish e =>
    exact (D.descend_zero hs ht n (D.cls 0 n x)).trans
      (heq_of_eq (congrArg (D.cls 0 n) (Subtype.ext (hx.trans e))))
  | @step r s a b e _ ih =>
    have hb : D.h r (s+2) (D.v r (s+1) b) = 0 := by
      rw [D.square, ← e, D.vv]
    let w : D.bridges r s := ⟨b, hb⟩
    have ex : x = D.horizontal r s w := Subtype.ext (hx.trans e)
    apply (D.descend_succ hs ht hr s (D.cls (r+1) s x)).trans
    have hleft : D.cls (r+1) s x = D.leftClass r s w :=
      congrArg (D.cls (r+1) s) ex
    rw [hleft, D.shift_apply]
    exact ih (Nat.le_of_succ_le hr) (D.vertical r s w) rfl

end Tables

namespace Augmentation
variable (A : Augmentation D B)

theorem baseEquiv_apply {p} (ν : (B.d (p+1)).ker) :
    A.baseEquiv p (ν : B.Cohomology p) = A.pullClass p ν := rfl

theorem standard {p} (hs : D.SpatialExact p) (ht : D.TimeExact)
    (ν : (B.d (p+1)).ker) (a : Chart.Pot D p)
    (chain : D.Stokes (A.pull (p+1) ν.val) a.val) :
    A.classification hs ht (ν : B.Cohomology p) = Chart.resolvedClass D p a := by
  simp only [classification, AddEquiv.trans_apply, AddEquiv.symm_apply_eq]
  rw [A.baseEquiv_apply]
  exact (eq_of_heq (Tables.Stokes.descend (A.pullCycle p ν) chain hs ht
    (Nat.le_refl p) (Chart.cycle D p a) rfl)).symm

end Augmentation

namespace Chart
variable {V Q : Type u} [AddCommGroup V] [AddCommGroup Q]
  {Z : AddSubgroup V} {S : ℕ → Type u} (C : Chart D Z S Q)

theorem toFlows_apply (r) (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (a : Pot D (r+1)) :
    C.toFlows r hs ht (resolvedClass D (r+1) a) = C.flowClass r a := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (resolvedSurj ht (r+1))
  have he : e.symm (resolvedClass D (r+1) a) = ↑a := e.symm_apply_apply (↑a)
  simp only [toFlows, AddEquiv.trans_apply]
  rw [he]
  rfl

/-- The abstract classification, evaluated at a particular cocycle and
a prism satisfying the componentwise Stokes equations. -/
theorem classification_apply (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1))
    (ht : D.TimeExact) (ν : (B.d (r+2)).ker) (a : Pot D (r+1))
    (chain : D.Stokes (A.pull (r+2) ν.val) a.val) :
    C.classification A r hs ht (ν : B.Cohomology (r+1)) = C.flowClass r a := by
  simp only [classification, AddEquiv.trans_apply]
  rw [A.standard hs ht ν a chain, C.toFlows_apply]

/-- No assumption that the standard formula defines a local, conserved
flow is necessary. Closedness of z gives the common background and the
Stokes components imply conservation. -/
theorem standard {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (a : E (r+1) 0)
    (chain : D.Stokes (A.pull (r+2) ν.val) a)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, C.table (r+1) a v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.classification A r hs ht (ν : B.Cohomology (r+1)) = (j : C.FlowQuotient r) := by
  let pot : Pot D (r+1) := ⟨a, chain.closed (A.closed _ _)⟩
  refine ⟨C.flowMap (r+1) pot, ?_, C.classification_apply A hs ht ν pot chain⟩
  intro v z
  change C.table (r+1) a (v+z.val) - C.table (r+1) a v = _
  rw [atZero, atZero, map_add, closed, add_zero]

end Chart

namespace Tables
variable {D : Tables E}

theorem Stokes.scale {n r s} {top : E 0 (n+1)} {a : E r s}
    (chain : D.Stokes top a) (u : ℤ) : D.Stokes (u • top) (u • a) := by
  induction chain with
  | finish e => exact .finish (by rw [map_zsmul, e])
  | step e _ ih => exact .step (by rw [map_zsmul, map_zsmul, e]) ih

/-- Product of the orientation factors encountered during the remaining r steps. -/
def multiplier (ε : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | r+1, s => ε s * multiplier ε r (s+1)

/-- Raw components, including the orientation sign at each mixed face. -/
inductive SignedStokes (D : Tables E) (ε : ℕ → ℤ) {n : ℕ} (top : E 0 (n+1)) :
    ∀ {r s : ℕ}, E r s → Prop
  | finish {a : E 0 n} : D.v 0 n a = top → SignedStokes D ε top a
  | step {r s} {a : E (r+1) s} {b : E r (s+1)} :
      D.v (r+1) s a = ε s • D.h r (s+1) b →
      SignedStokes D ε top b → SignedStokes D ε top a

theorem SignedStokes.orient {n r s} {ε : ℕ → ℤ} {top : E 0 (n+1)} {a : E r s}
    (chain : D.SignedStokes ε top a) :
    D.Stokes (multiplier ε r s • top) a := by
  induction chain with
  | finish e =>
    rw [multiplier, one_zsmul]
    exact .finish e
  | @step r s a b e _ ih =>
    rw [multiplier, mul_zsmul]
    exact .step (by rw [map_zsmul, e]) (ih.scale (ε s))

/-- In the convention d_total = d_time + (−1)^s d_space, the component
in time degree s+1 of the mixed Stokes relation has the following sign. -/
theorem time_first_step {r s} (a : E (r+1) s) (b : E r (s+1))
    (e : D.v (r+1) s a + ((-1:ℤ)^(s+1)) • D.h r (s+1) b = 0) :
    D.v (r+1) s a = ((-1:ℤ)^s) • D.h r (s+1) b := by
  rw [pow_succ, mul_neg_one, neg_zsmul, ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

theorem time_first_multiplier (r s : ℕ) :
    multiplier (fun i => (-1:ℤ)^i) r s =
      (-1:ℤ)^(r*s + ∑ i ∈ Finset.range r, i) := by
  induction r generalizing s with
  | zero => simp [multiplier]
  | succ r ih =>
    rw [multiplier, ih, ← pow_add, Finset.sum_range_succ, Nat.succ_mul, Nat.mul_succ]
    congr 1
    omega

end Tables

namespace Chart
variable {V Q : Type u} [AddCommGroup V] [AddCommGroup Q]
  {Z : AddSubgroup V} {S : ℕ → Type u} (C : Chart D Z S Q)

/-- The outgoing sign is the product of the sign of the common endpoint,
the mixed-face signs and the sign of the spatial prism. This test works
with arbitrary integer scalings and hence also with orientation reversals. -/
theorem signed_standard {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (a : E (r+1) 0)
    (ε : ℕ → ℤ) (first last : ℤ)
    (chain : D.SignedStokes ε (last • A.pull (r+2) ν.val) a)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, first • C.table (r+1) a v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.classification A r hs ht
        ((first * (Tables.multiplier ε (r+1) 0 * last)) • (ν : B.Cohomology (r+1))) =
        (j : C.FlowQuotient r) := by
  let k := first * (Tables.multiplier ε (r+1) 0 * last)
  have eq : (↑(k • ν) : B.Cohomology (r+1)) = k • (ν : B.Cohomology (r+1)) :=
    map_zsmul (QuotientAddGroup.mk' (B.bd (r+1)).range) k ν
  have st : D.Stokes (A.pull (r+2) (k • ν).val) (first • a) := by
    change D.Stokes (A.pull (r+2) (k • ν.val)) _
    rw [map_zsmul]
    unfold k
    rw [mul_zsmul, mul_zsmul]
    exact chain.orient.scale first
  have selector (v : V) : C.table (r+1) (first • a) v = θ v (-(d v)) := by
    rw [map_zsmul, Pi.smul_apply, atZero]
  have answer := C.standard A hs ht (k • ν) (first • a) st d closed θ selector
  rw [eq] at answer
  exact answer

/-- In particular, when the orientations are coherent, the actual readout
is the image of [ν] under the unmodified classification. -/
theorem oriented_standard {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (a : E (r+1) 0)
    (ε : ℕ → ℤ) (first last : ℤ)
    (chain : D.SignedStokes ε (last • A.pull (r+2) ν.val) a)
    (orientation : first * (Tables.multiplier ε (r+1) 0 * last) = 1)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, first • C.table (r+1) a v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.classification A r hs ht (ν : B.Cohomology (r+1)) = (j : C.FlowQuotient r) := by
  have e := C.signed_standard A hs ht ν a ε first last chain d closed θ atZero
  rw [orientation, one_zsmul] at e
  exact e

end Chart

namespace Tables

/-- Gather the mixed bidegree equations of d_total Θ = ν(g) − ν(A).
Only the time endpoint and the mixed degrees enter this construction.
The purely spatial component −ν(A) disappears upon taking the time difference. -/
theorem time_first_of_total {n} (top : E 0 (n+1)) (F : ∀ i j, E i j)
    (finish : D.v 0 n (F 0 n) = top)
    (mixed : ∀ i j, i+1+j = n →
      D.v (i+1) j (F (i+1) j) + ((-1:ℤ)^(j+1)) • D.h i (j+1) (F i (j+1)) = 0)
    (r s) (deg : r+s = n) :
    D.SignedStokes (fun i => (-1:ℤ)^i) top (F r s) := by
  induction r generalizing s with
  | zero =>
    rw [Nat.zero_add] at deg
    subst s
    exact .finish finish
  | succ r ih =>
    exact .step (time_first_step _ _ (mixed r s deg)) (ih (s+1) (by omega))

/-- Sign contributed by time-first product orientations, namely
(−1)^(0+1+⋯+(p−1)). -/
def timeSign (p : ℕ) : ℤ := (-1:ℤ)^(∑ i ∈ Finset.range p, i)

theorem timeSign_sq (p) : timeSign p * timeSign p = 1 := by
  unfold timeSign
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem timeSign_eq (p) : multiplier (fun i => (-1:ℤ)^i) p 0 = timeSign p := by
  rw [time_first_multiplier, Nat.mul_zero, Nat.zero_add]
  rfl

end Tables

namespace Chart

variable {V Q : Type u} [AddCommGroup V] [AddCommGroup Q]
  {Z : AddSubgroup V} {S : ℕ → Type u} (C : Chart D Z S Q)

/-- Time-first product formula with an explicit terminal orientation.
No quotient identities are hypotheses. Only the time endpoint, mixed
differentials, and the spatial readout are supplied. -/
theorem total_stokes {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (F : ∀ i j, E i j) (last : ℤ)
    (finish : D.v 0 (r+1) (F 0 (r+1)) = last • A.pull (r+2) ν.val)
    (mixed : ∀ i j, i+1+j = r+1 →
      D.v (i+1) j (F (i+1) j) + ((-1:ℤ)^(j+1)) • D.h i (j+1) (F i (j+1)) = 0)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, C.table (r+1) (F (r+1) 0) v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.classification A r hs ht
        ((Tables.timeSign (r+1) * last) • (ν : B.Cohomology (r+1))) =
        (j : C.FlowQuotient r) := by
  have ch := Tables.time_first_of_total _ F finish mixed (r+1) 0 rfl
  have ans := C.signed_standard A hs ht ν _ _ 1 last ch d closed θ
    (fun v => (one_zsmul _).trans (atZero v))
  rw [one_mul, Tables.timeSign_eq] at ans
  exact ans

/-- With terminal orientation (−1)^(0+⋯+r), the comparison is sign-free. -/
theorem total_stokes_oriented {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (F : ∀ i j, E i j)
    (finish : D.v 0 (r+1) (F 0 (r+1)) = Tables.timeSign (r+1) • A.pull (r+2) ν.val)
    (mixed : ∀ i j, i+1+j = r+1 →
      D.v (i+1) j (F (i+1) j) + ((-1:ℤ)^(j+1)) • D.h i (j+1) (F i (j+1)) = 0)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, C.table (r+1) (F (r+1) 0) v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.classification A r hs ht (ν : B.Cohomology (r+1)) = (j : C.FlowQuotient r) := by
  have ans := C.total_stokes A hs ht ν F _ finish mixed d closed θ atZero
  rw [Tables.timeSign_sq, one_zsmul] at ans
  exact ans


/-- The sign change is an additive involution on any coefficient group. -/
def orientationEquiv (p : ℕ) (H : Type u) [AddCommGroup H] : H ≃+ H where
  toFun x := Tables.timeSign p • x
  invFun x := Tables.timeSign p • x
  left_inv x := by dsimp only; rw [← mul_zsmul, Tables.timeSign_sq, one_zsmul]
  right_inv x := by dsimp only; rw [← mul_zsmul, Tables.timeSign_sq, one_zsmul]
  map_add' _ _ := zsmul_add _ _ _

/-- The orientation adjustment needed when raw time-first Stokes has
positive common endpoint and no change of the spatial readout. -/
def timeFirstClassification (A : Augmentation D B) (r : ℕ)
    (hs : D.SpatialExact (r+1)) (ht : D.TimeExact) :
    B.Cohomology (r+1) ≃+ C.FlowQuotient r :=
  (orientationEquiv (r+1) _).trans (C.classification A r hs ht)

/-- With the raw total differential and both endpoints positive, this
explicitly oriented isomorphism sends [ν] to the prescribed [j^ν]. -/
theorem timeFirstClassification_apply {W : Type u} [AddCommGroup W]
    (A : Augmentation D B) {r} (hs : D.SpatialExact (r+1)) (ht : D.TimeExact)
    (ν : (B.d (r+2)).ker) (F : ∀ i j, E i j)
    (finish : D.v 0 (r+1) (F 0 (r+1)) = A.pull (r+2) ν.val)
    (mixed : ∀ i j, i+1+j = r+1 →
      D.v (i+1) j (F (i+1) j) + ((-1:ℤ)^(j+1)) • D.h i (j+1) (F i (j+1)) = 0)
    (d : V →+ W) (closed : ∀ z : Z, d z.val = 0)
    (θ : V → W → S (r+1) → Q)
    (atZero : ∀ v, C.table (r+1) (F (r+1) 0) v = θ v (-(d v))) :
    ∃ j : C.flows (r+1), (∀ v z, j.val v z = θ (v+z.val) (-(d v)) - θ v (-(d v))) ∧
      C.timeFirstClassification A r hs ht (ν : B.Cohomology (r+1)) =
        (j : C.FlowQuotient r) := by
  have ans := C.total_stokes A hs ht ν F 1 (by rw [one_zsmul, finish]) mixed d closed θ atZero
  rw [mul_one] at ans
  exact ans

end Chart

end Braiding.Descent

#print axioms Braiding.Descent.Chart.standard
#print axioms Braiding.Descent.Chart.signed_standard
#print axioms Braiding.Descent.Chart.oriented_standard

#print axioms Braiding.Descent.Chart.total_stokes
#print axioms Braiding.Descent.Chart.total_stokes_oriented

#print axioms Braiding.Descent.Chart.timeFirstClassification_apply
