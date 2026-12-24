import Braiding.DescentRelative
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel

/-!
# The concrete local transport quotient

V consists of cochain labels, Z is their closed subgroup, and N i is the
kernel of restriction to the i-th face. We do not assume labels and moves
can be specified independently on adjacent faces. A table on a face reads
only the two restrictions, exactly when it is constant modulo N i in both
arguments. The local primitive is constructed separately on each orbit.
-/

noncomputable section
namespace Braiding.Descent
universe u
variable {V I J Q : Type u} [AddCommGroup V] [AddCommGroup Q]

def Reads (N : I → AddSubgroup V) (f : V → I → Q) : Prop :=
  ∀ i a b, a - b ∈ N i → f a i = f b i

def Local (Z : AddSubgroup V) (N : I → AddSubgroup V) (j : V → Z → I → Q) : Prop :=
  ∀ i a b (z w : Z), a - b ∈ N i → z.val - w.val ∈ N i → j a z i = j b w i

def Law (Z : AddSubgroup V) (j : V → Z → I → Q) : Prop :=
  ∀ a z w, j a z + j (a + z.val) w = j a (z+w)

/-- A reference label in each local orbit, with a closed move that reaches
the given label after restriction. -/
theorem orbit_references (Z N : AddSubgroup V) :
    ∃ (b : V → V) (z : V → Z), (∀ a c, a-c ∈ Z ⊔ N → b a = b c) ∧
      ∀ a, a - (b a + (z a).val) ∈ N := by
  let p := QuotientAddGroup.mk' (Z ⊔ N)
  have hp := QuotientAddGroup.mk'_surjective (Z ⊔ N)
  let b := fun a => Function.surjInv hp (p a)
  have eq : ∀ a c, p a = p c ↔ a-c ∈ Z ⊔ N := by
    intro a c
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff _
  have lift : ∀ a, ∃ z : Z, a - (b a + z.val) ∈ N := by
    intro a
    have ha := (eq a (b a)).mp (Function.surjInv_eq hp (p a)).symm
    obtain ⟨z, n, e⟩ := AddSubgroup.mem_sup'.mp ha
    refine ⟨z, ?_⟩
    rw [show a - (b a + z.val) = (a - b a) - z.val by abel, ← e, add_sub_cancel_left]
    exact n.property
  exact ⟨b, fun a => (lift a).choose, fun a c h =>
    congrArg (Function.surjInv hp) ((eq a c).mpr h), fun a => (lift a).choose_spec⟩

theorem face_primitive (Z N : AddSubgroup V) (j : V → Z → Q)
    (loc : ∀ a b (z w : Z), a-b ∈ N → z.val-w.val ∈ N → j a z = j b w)
    (law : ∀ a z w, j a z + j (a + z.val) w = j a (z+w)) :
    ∃ f : V → Q, (∀ a b, a-b ∈ N → f a = f b) ∧
      ∀ a (w : Z), f (a+w.val) - f a = j a w := by
  obtain ⟨b, z, same, arrive⟩ := orbit_references Z N
  refine ⟨fun a => j (b a) (z a), ?_, ?_⟩
  · intro a c h
    have e := same a c (AddSubgroup.mem_sup_right h)
    have ha := arrive a
    rw [e] at ha
    apply loc
    · rw [e, sub_self]; exact N.zero_mem
    · have hn := N.sub_mem h (N.sub_mem ha (arrive c))
      convert hn using 1
      abel
  · intro a w
    have e := same (a+w.val) a (by
      rw [add_sub_cancel_left]
      exact AddSubgroup.mem_sup_left w.property)
    have ha := arrive (a+w.val)
    rw [e] at ha
    have d : (z (a+w.val)).val - (z a+w).val ∈ N := by
      change (z (a+w.val)).val - ((z a).val + w.val) ∈ N
      have hn := N.sub_mem (arrive a) ha
      convert hn using 1
      abel
    dsimp only
    rw [e, loc (b a) (b a) (z (a+w.val)) (z a+w) (by rw [sub_self]; exact N.zero_mem) d,
      ← law, add_sub_cancel_left]
    exact (loc a _ w w (arrive a) (by rw [sub_self]; exact N.zero_mem)).symm

/-- Local group law ⇔ local potential difference. This uses neither conservation
nor an assumption about exactness of the spatial rows. -/
theorem local_law_iff (Z : AddSubgroup V) (N : I → AddSubgroup V)
    (j : V → Z → I → Q) :
    Local Z N j ∧ Law Z j ↔
      ∃ f : V → I → Q, Reads N f ∧ ∀ a w, j a w = f (a+w.val) - f a := by
  constructor
  · rintro ⟨loc, law⟩
    have hi := fun i => face_primitive Z (N i) (fun a z => j a z i)
      (loc i) (fun a z w => congrFun (law a z w) i)
    exact ⟨fun a i => (hi i).choose a, fun i => (hi i).choose_spec.1,
      fun a w => funext fun i => ((hi i).choose_spec.2 a w).symm⟩
  · rintro ⟨f, hf, he⟩
    constructor
    · intro i a b z w h d
      have hab : (a+z.val)-(b+w.val) ∈ N i := by
        rw [show a+z.val-(b+w.val) = (a-b)+(z.val-w.val) by abel]
        exact (N i).add_mem h d
      rw [he, he, Pi.sub_apply, Pi.sub_apply, hf i _ _ hab, hf i _ _ h]
    · intro a z w
      rw [he, he, he, add_assoc]
      change _ = f (a + (z.val + w.val)) - f a
      abel

variable {E : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (E r s)]

/-- Geometric dictionary in time degree zero. The endpoint condition expresses
that all pairs (a,a+z) occur as endpoints after restriction to each face. -/
structure Chart (D : Tables E) (Z : AddSubgroup V) (S : ℕ → Type u)
    (Q : Type u) [AddCommGroup Q] where
  n : ∀ r, S r → AddSubgroup V
  d : ∀ r, (S r → Q) →+ (S (r+1) → Q)
  table : ∀ r, E r 0 →+ V → S r → Q
  locality : ∀ r a, Reads (n r) (table r a)
  extend : ∀ r f, Reads (n r) f → ∃ a, table r a = f
  space : ∀ r a v, table (r+1) (D.h r 0 a) v = d r (table r a v)
  endpoints : ∀ r a, D.v r 0 a = 0 ↔
    ∀ v (z : Z), table r a (v+z.val) = table r a v

namespace Chart
variable {D : Tables E} {Z : AddSubgroup V} {S : ℕ → Type u} (C : Chart D Z S Q)

/-- Representatives a with h v a = 0. -/
abbrev Pot (D : Tables E) (r : ℕ) := ↥((D.h r 1).comp (D.v r 0)).ker

def read (r : ℕ) : Pot D r →+ V → Z → S r → Q :=
  AddMonoidHom.mk' (fun a v z =>
    C.table r a.val (v+z.val) - C.table r a.val v) (by
      intro a b
      funext v z
      change C.table r (a.val+b.val) (v+z.val) - C.table r (a.val+b.val) v =
        (C.table r a.val (v+z.val) - C.table r a.val v) +
        (C.table r b.val (v+z.val) - C.table r b.val v)
      rw [map_add, Pi.add_apply, Pi.add_apply]; abel)

def flows (r) := (C.read r).range

theorem conserved_iff (r) (a : E r 0) :
    D.h r 1 (D.v r 0 a) = 0 ↔
      ∀ v (z : Z), C.d r (C.table r a (v+z.val) - C.table r a v) = 0 := by
  rw [D.square, C.endpoints]
  simp only [C.space, map_sub, sub_eq_zero]

theorem mem_flows (r) (j : V → Z → S r → Q) :
    j ∈ C.flows r ↔ Local Z (C.n r) j ∧ Law Z j ∧ ∀ v z, C.d r (j v z) = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    have e := (local_law_iff Z (C.n r) (C.read r a)).mpr
      ⟨C.table r a.val, C.locality r a.val, fun _ _ => rfl⟩
    exact ⟨e.1, e.2, (C.conserved_iff r a.val).mp a.property⟩
  · rintro ⟨loc, law, hj⟩
    obtain ⟨f, hf, he⟩ := (local_law_iff Z (C.n r) j).mp ⟨loc, law⟩
    obtain ⟨a, rfl⟩ := C.extend r f hf
    have h := (C.conserved_iff r a).mpr (fun v z => by rw [← he]; exact hj v z)
    exact ⟨⟨a, h⟩, (funext fun v => funext (he v)).symm⟩

def flowMap (r) : Pot D r →+ C.flows r :=
  (C.read r).codRestrict _ fun x => ⟨x, rfl⟩

def decoratePot (D : Tables E) (r) : E r 0 →+ Pot D (r+1) :=
  (-(D.h r 0)).codRestrict _ fun x => by
    change D.h (r+1) 1 (D.v (r+1) 0 (-(D.h r 0 x))) = 0
    rw [D.square, map_neg, D.hh, neg_zero, map_zero]

def decorations (r) : AddSubgroup (C.flows (r+1)) :=
  ((C.flowMap (r+1)).comp (decoratePot D r)).range

theorem decoration_apply (r) (a : E r 0) (v : V) (z : Z) :
    C.read (r+1) (decoratePot D r a) v z =
      C.d r (C.table r a v - C.table r a (v+z.val)) := by
  change C.table (r+1) (-(D.h r 0 a)) (v+z.val) -
    C.table (r+1) (-(D.h r 0 a)) v = _
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, C.space, C.space, map_sub]
  abel

/-- The normalization λ(0)=0 does not cost a class. -/
theorem mem_decorations (r) (j : C.flows (r+1)) :
    j ∈ C.decorations r ↔ ∃ l : V → S r → Q, Reads (C.n r) l ∧ l 0 = 0 ∧
      ∀ v z, j.val v z = C.d r (l v - l (v+z.val)) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun v => C.table r a v - C.table r a 0, ?_, sub_self _, ?_⟩
    · intro i u v h
      dsimp only
      rw [Pi.sub_apply, Pi.sub_apply, C.locality r a i u v h]
    · intro v z
      change C.read (r+1) (decoratePot D r a) v z = _
      rw [C.decoration_apply, sub_sub_sub_cancel_right]
  · rintro ⟨l, hl, _, he⟩
    obtain ⟨a, rfl⟩ := C.extend r l hl
    refine ⟨a, Subtype.ext ?_⟩
    change C.read (r+1) (decoratePot D r a) = j.val
    funext v z
    exact (C.decoration_apply r a v z).trans (he v z).symm

abbrev FlowQuotient (r) := C.flows (r+1) ⧸ C.decorations r

def flowClass (r) : Pot D (r+1) →+ C.FlowQuotient r :=
  (QuotientAddGroup.mk' _).comp (C.flowMap (r+1))

theorem flowSurj (r) : Function.Surjective (C.flowClass r) := by
  intro y
  obtain ⟨j, rfl⟩ := QuotientAddGroup.mk'_surjective (C.decorations r) y
  obtain ⟨a, ha⟩ := j.property
  exact ⟨a, congrArg (QuotientAddGroup.mk' (C.decorations r)) (Subtype.ext ha)⟩

def cycle (D : Tables E) (r) : Pot D r →+ D.cycles r 1 :=
  ((D.v r 0).comp ((D.h r 1).comp (D.v r 0)).ker.subtype).codRestrict _ fun a =>
    ⟨a.property, D.vv _ _ _⟩

def resolvedClass (D : Tables E) (r) : Pot D r →+ D.Classes r 0 :=
  (D.cls r 0).comp (cycle D r)

theorem resolvedSurj (ht : D.TimeExact) (r) :
    Function.Surjective (resolvedClass D r) := by
  intro x
  obtain ⟨j, rfl⟩ := D.cls_surjective r 0 x
  obtain ⟨hj, vj⟩ := D.mem_cycles.mp j.property
  obtain ⟨a, ha⟩ := ht r 0 _ vj
  have h : D.h r 1 (D.v r 0 a) = 0 := by rw [ha, hj]
  exact ⟨⟨a, h⟩, congrArg (D.cls r 0) (Subtype.ext ha)⟩

theorem read_eq_iff (r) (a b : Pot D r) :
    C.read r a = C.read r b ↔ D.v r 0 a.val = D.v r 0 b.val := by
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := D.v r 0 a.val), ← map_sub,
    C.endpoints]
  constructor
  · intro e v z
    have h := congrFun (congrFun e v) z
    exact sub_eq_zero.mp h
  · intro h
    funext v z
    exact sub_eq_zero.mpr (h v z)

theorem classKernel (r) (hs : D.SpatialExact (r+1)) :
    (resolvedClass D (r+1)).ker = (C.flowClass r).ker := by
  ext a
  change D.cls (r+1) 0 (cycle D (r+1) a) = 0 ↔
    (C.flowMap (r+1) a : C.FlowQuotient r) = 0
  rw [D.zero_iff_decoration hs (Nat.lt_succ_self r), QuotientAddGroup.eq_zero_iff,
    decorations, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨-l, Subtype.ext ((C.read_eq_iff _ _ _).mpr ?_)⟩
    change D.v (r+1) 0 (-(D.h r 0 (-l))) = D.v (r+1) 0 a.val
    rw [map_neg (D.h r 0), neg_neg, ← D.square]
    exact (sub_eq_zero.mp hl).symm
  · rintro ⟨l, hl⟩
    have he := (C.read_eq_iff _ (decoratePot D r l) a).mp (congrArg Subtype.val hl)
    change D.v (r+1) 0 (-(D.h r 0 l)) = D.v (r+1) 0 a.val at he
    refine ⟨-l, sub_eq_zero.mpr ?_⟩
    rw [D.square, map_neg]
    exact he.symm

/-- The concrete group of tables j(v,z), modulo the normalized decorations. -/
def toFlows (r) (hs : D.SpatialExact (r+1)) (ht : D.TimeExact) :
    D.Classes (r+1) 0 ≃+ C.FlowQuotient r :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (resolvedSurj ht (r+1))).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (C.classKernel r hs)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (C.flowSurj r)))

/-- Theorem 5.6, algebraic part, in degree p=r+1. -/
def classification {K : ℕ → Type u} [∀ s, AddCommGroup (K s)] {B : Base K}
    (A : Augmentation D B) (r) (hs : D.SpatialExact (r+1)) (ht : D.TimeExact) :
    B.Cohomology (r+1) ≃+ C.FlowQuotient r :=
  (A.classification hs ht).trans (C.toFlows r hs ht)


/-- Concrete relative detection. The ambient labeling group may be used on
the marked piece as well: its face kernels forget every unused coordinate.
Vanishing of the entire j-table on that piece gives normalized λ there equal
to zero, with the sign convention of the paper. -/
theorem detect {F : ℕ → ℕ → Type u} [∀ r s, AddCommGroup (F r s)]
    {M : Tables F} {S' : ℕ → Type u} (R : Restriction D M)
    (C' : Chart M Z S' Q) (incl : ∀ r, S' r → S r)
    (agree : ∀ r a v i, C'.table r (R.res r 0 a) v i = C.table r a v (incl r i))
    (r : ℕ) (hs : D.SpatialExact (r+1)) (hm : M.SpatialExact r)
    (ht : D.TimeExact) (c : R.Constants)
    (j : V → Z → S (r+1) → Q)
    (loc : Local Z (C.n (r+1)) j) (law : Law Z j)
    (conserves : ∀ v z, C.d (r+1) (j v z) = 0)
    (zeroOn : ∀ v z i, j v z (incl (r+1) i) = 0) :
    ∃ l : V → S r → Q, Reads (C.n r) l ∧ l 0 = 0 ∧
      (∀ v i, l v (incl r i) = 0) ∧
      ∀ v z, j v z + C.d r (l v - l (v+z.val)) = 0 := by
  obtain ⟨a, rfl⟩ := (C.mem_flows (r+1) j).mpr ⟨loc,law,conserves⟩
  have zero : R.res (r+1) 1 (D.v (r+1) 0 a.val) = 0 := by
    rw [R.vres, C'.endpoints]
    intro v z
    funext i
    rw [agree, agree]
    exact sub_eq_zero.mp (zeroOn v z i)
  obtain ⟨b, rb, hb⟩ := R.detect hs hm ht c (Nat.lt_succ_self r)
    (D.v (r+1) 0 a.val) a.property (D.vv _ _ _) zero
  rw [map_neg, D.square, ← sub_eq_add_neg, ← map_sub, C.endpoints] at hb
  refine ⟨fun v => C.table r b v - C.table r b 0, ?_, sub_self _, ?_, ?_⟩
  · intro i u v h
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, C.locality r b i u v h]
  · intro v i
    dsimp only
    rw [Pi.sub_apply, ← agree, ← agree, rb, map_zero]
    exact sub_self _
  · intro v z
    have h := hb v z
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, C.space, C.space] at h
    change C.table (r+1) a.val (v+z.val) - C.table (r+1) a.val v + _ = 0
    rw [sub_sub_sub_cancel_right, map_sub]
    calc
      _ = (C.table (r+1) a.val (v+z.val) - C.d r (C.table r b (v+z.val))) -
          (C.table (r+1) a.val v - C.d r (C.table r b v)) := by abel
      _ = 0 := sub_eq_zero.mpr h

end Chart
end Braiding.Descent

#print axioms Braiding.Descent.Chart.classification
#print axioms Braiding.Descent.Restriction.detect
#print axioms Braiding.Descent.Chart.detect
