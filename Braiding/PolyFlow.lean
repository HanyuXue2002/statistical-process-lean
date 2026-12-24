import Braiding.PolyLocalFlow
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Theorem 4.1. Local conserved flows modulo single-face decorations

The two terms of the quotient are additive groups of actual edge tables. In
particular, values on nonadjacent faces carry no extra data. H² denotes the
normalized inhomogeneous bar model with trivial action. The coefficients may be
any torsion-free abelian group, including positive rationals in additive notation.
-/

namespace PolyFlow

variable {I G A : Type*} [AddCommGroup G] [AddCommGroup A] {X : Mesh I}

omit [AddCommGroup G] in
private theorem arc_congr (B : I → I → G → G → A) (v w : I → G) (k j : I)
    (t : List I) (hk : v k = w k) (hj : v j = w j) (ht : ∀ l ∈ t, v l = w l) :
    arc B v k j t = arc B w k j t := by
  induction t generalizing j with
  | nil => simp only [arc, hk, hj]
  | cons l t ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp ht
    rw [arc, arc, ih l hl ht, hj, hl]

omit [AddCommGroup G] in
/-- Ordinary conservation for a single global labeling gives the version
used by the local proof, with no assumptions on the number of faces at a vertex. -/
theorem conserved_of_vertex_law {B : I → I → G → G → A}
    (flip : ∀ {i j}, X.edge i j → ∀ a b, B j i b a = - B i j a b)
    (bal : ∀ {i j k t}, X.polygon i j k t → ∀ v : I → G,
      B i j (v i) (v j) + arc B v k j t = B i k (v i) (v k)) :
    Conserved X B := by
  classical
  refine ⟨flip, ?_⟩
  intro i j k t hp a v
  let w : I → G := fun l => if l = i then a else v l
  have hi : w i = a := by simp [w]
  have same : ∀ l ∈ j :: k :: t, w l = v l := by
    intro l hl
    have hli : l ≠ i := fun h => (List.nodup_cons.mp (X.simple hp)).1 (h ▸ hl)
    simp [w, hli]
  obtain ⟨hj, hkt⟩ := List.forall_mem_cons.mp same
  obtain ⟨hk, ht⟩ := List.forall_mem_cons.mp hkt
  have h := bal hp w
  rw [arc_congr B w v k j t hk hj ht, hi, hj, hk] at h
  exact h

omit [AddCommGroup G] in
private theorem arc_add (B C : I → I → G → G → A) (v : I → G) (k j : I) (t : List I) :
    arc (fun i j a b => B i j a b + C i j a b) v k j t = arc B v k j t + arc C v k j t := by
  induction t generalizing j with
  | nil => rfl
  | cons l t ih => rw [arc, arc, arc, ih]; abel

omit [AddCommGroup G] in
private theorem arc_neg (B : I → I → G → G → A) (v : I → G) (k j : I) (t : List I) :
    arc (fun i j a b => -B i j a b) v k j t = -arc B v k j t := by
  induction t generalizing j with
  | nil => rfl
  | cons l t ih => rw [arc, arc, ih]; abel

omit [AddCommGroup G] in
private theorem conserved_add {B C : I → I → G → G → A}
    (h : Conserved X B) (h' : Conserved X C) :
    Conserved X (fun i j a b => B i j a b + C i j a b) where
  flip := by intro i j e a b; rw [h.flip e, h'.flip e]; abel
  balance := by
    intro i j k t hp a v
    rw [arc_add, ← h.balance hp a v, ← h'.balance hp a v]
    abel

omit [AddCommGroup G] in
private theorem conserved_neg {B : I → I → G → G → A} (h : Conserved X B) :
    Conserved X (fun i j a b => -B i j a b) where
  flip := by intro i j e a b; rw [h.flip e]
  balance := by
    intro i j k t hp a v
    rw [arc_neg, ← h.balance hp a v]
    abel

/-- Edge tables, indexed only by incident pairs of faces. -/
abbrev Table (X : Mesh I) (G A : Type*) := ∀ i j : I, PLift (X.edge i j) → G → G → G → A

def Flow.table (F : Flow X G A) : Table X G A := fun i j _ => F.J i j

def Flow.sum (F H : Flow X G A) : Flow X G A where
  J := fun i j a b g => F.J i j a b g + H.J i j a b g
  cons := fun g => conserved_add (F.cons g) (H.cons g)
  law := by
    intro i j e a b g h
    rw [← F.law e a b g h, ← H.law e a b g h]
    abel

def Flow.opp (F : Flow X G A) : Flow X G A where
  J := fun i j a b g => - F.J i j a b g
  cons := fun g => conserved_neg (F.cons g)
  law := by
    intro i j e a b g h
    rw [← F.law e a b g h]
    abel

/-- The boundary circulation contributed by a family of face functions. -/
def Flow.decorate (X : Mesh I) (l : I → G → A) : Flow X G A where
  J := fun i j a b g => (l i a - l i (a + g)) - (l j b - l j (b + g))
  cons := fun g => conservedPotential X (fun i a => l i a - l i (a + g))
  law := by intro i j e a b g h; simp only [add_assoc]; abel

/-- The additive group of local polygonally conserved flows. -/
def flows (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] :
    AddSubgroup (Table X G A) where
  carrier := { T | ∃ F : Flow X G A, F.table = T }
  zero_mem' := by
    refine ⟨Flow.decorate X (fun _ _ => 0), ?_⟩
    funext i j e a b g
    change ((0 : A) - 0) - (0 - 0) = 0
    simp
  add_mem' := by
    rintro _ _ ⟨F, rfl⟩ ⟨H, rfl⟩
    exact ⟨F.sum H, rfl⟩
  neg_mem' := by
    rintro _ ⟨F, rfl⟩
    exact ⟨F.opp, rfl⟩

def Flow.pack (F : Flow X G A) : flows X G A := ⟨F.table, F, rfl⟩

/-- Cochains for the normalized degree-two bar model. -/
def cycles (G A : Type*) [AddCommGroup G] [AddCommGroup A] : AddSubgroup (G → G → A) where
  carrier := { u | ∃ c : Cocycle G A, c.val = u }
  zero_mem' := ⟨⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl, by intros; rfl⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨⟨fun a b => u.val a b + v.val a b, ?_, ?_, ?_⟩, rfl⟩
    · intro g; simp [u.zero_left, v.zero_left]
    · intro a; simp [u.zero_right, v.zero_right]
    · intro a g h
      rw [add_add_add_comm, u.assoc, v.assoc]
      abel
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨fun a b => -u.val a b, ?_, ?_, ?_⟩, rfl⟩
    · intro g; simp [u.zero_left]
    · intro a; simp [u.zero_right]
    · intro a g h
      rw [← neg_add, u.assoc]
      abel

def Cocycle.pack (u : Cocycle G A) : cycles G A := ⟨u.val, u, rfl⟩

def boundaries (G A : Type*) [AddCommGroup G] [AddCommGroup A] :
    AddSubgroup (cycles G A) where
  carrier := { u | ∃ l : G → A, l 0 = 0 ∧ ∀ a g, u.val a g = l a + l g - l (a + g) }
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, ?_⟩
    intro a g
    change (0 : A) = 0 + 0 - 0
    simp
  add_mem' := by
    rintro u v ⟨l, hl, hu⟩ ⟨k, hk, hv⟩
    refine ⟨fun a => l a + k a, by simp [hl, hk], ?_⟩
    intro a g
    change u.val a g + v.val a g = _
    rw [hu, hv]
    dsimp only
    abel
  neg_mem' := by
    rintro u ⟨l, hl, hu⟩
    refine ⟨fun a => -l a, by simp [hl], ?_⟩
    intro a g
    change -u.val a g = _
    rw [hu]
    dsimp only
    abel

abbrev H2 (G A : Type*) [AddCommGroup G] [AddCommGroup A] :=
  (cycles G A) ⧸ boundaries G A

/-- The single-face measurement, as an additive homomorphism. -/
def read (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] (i : I) :
    flows X G A →+ cycles G A where
  toFun T := ⟨fun a g => T.val i (X.nbr i) ⟨X.adj i⟩ a 0 g -
                          T.val i (X.nbr i) ⟨X.adj i⟩ 0 0 g, by
    obtain ⟨F, hF⟩ := T.property
    exact ⟨F.face i, by rw [← hF]; rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext a g
    change (0 : A) - 0 = 0
    simp
  map_add' := by
    intro T U
    apply Subtype.ext
    funext a g
    dsimp
    abel

def readClass (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] (i : I) :
    flows X G A →+ H2 G A :=
  (QuotientAddGroup.mk' (boundaries G A)).comp (read X G A i)

/-- Superpose a boundary decoration for each face. Constant terms in a
decoration cancel, so the full domain is convenient for this homomorphism. -/
def decorate (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] :
    (I → G → A) →+ flows X G A where
  toFun l := (Flow.decorate X l).pack
  map_zero' := by
    apply Subtype.ext
    funext i j e a b g
    change ((0 : A) - 0) - (0 - 0) = 0
    simp
  map_add' := by
    intro l k
    apply Subtype.ext
    funext i j e a b g
    simp only [Flow.pack, Flow.table, Flow.decorate, AddSubgroup.coe_add, Pi.add_apply]
    abel

/-- All decorations. The theorem below also identifies this group with the
subgroup generated by the normalized single-face ones in the paper. -/
def decorations (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] :=
  (decorate X G A).range

def SingleFace (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] :
    Set (flows X G A) :=
  { T | ∃ (f : I) (l : I → G → A), l f 0 = 0 ∧
    (∀ i, i ≠ f → ∀ a, l i a = 0) ∧ decorate X G A l = T }

theorem generated_by_single_faces [Finite I] :
    decorations X G A = AddSubgroup.closure (SingleFace X G A) := by
  classical
  let _ := Fintype.ofFinite I
  refine le_antisymm ?_ ((AddSubgroup.closure_le _).mpr ?_)
  · rintro _ ⟨l, rfl⟩
    let one : I → I → G → A := fun f i a => if i = f then l i a - l i 0 else 0
    have he : ∑ f, one f = fun i a => l i a - l i 0 := by
      funext i a
      simp [Finset.sum_apply, one]
    have he' : decorate X G A l = ∑ f, decorate X G A (one f) := by
      rw [← map_sum, he]
      apply Subtype.ext
      funext i j e a b g
      change (l i a - l i (a + g)) - (l j b - l j (b + g)) =
        (l i a - l i 0 - (l i (a + g) - l i 0)) -
        (l j b - l j 0 - (l j (b + g) - l j 0))
      abel
    rw [he']
    apply AddSubgroup.sum_mem
    intro f _
    apply AddSubgroup.subset_closure
    exact ⟨f, one f, by simp [one], by intro i h a; simp [one, h], rfl⟩
  · rintro _ ⟨f, l, _, _, rfl⟩
    exact ⟨l, rfl⟩

/-- Different face choices give the identical class, for every flow. -/
theorem readClass_independent (T : flows X G A) (i j : I) :
    readClass X G A i T = readClass X G A j T := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨F, rfl⟩ := hT
  change ((F.face i).pack : H2 G A) = ((F.face j).pack : H2 G A)
  apply QuotientAddGroup.eq.mpr
  obtain ⟨l, hl, h⟩ := F.sameClass i j
  refine ⟨l, hl, ?_⟩
  intro a g
  change -(F.face i).val a g + (F.face j).val a g = _
  rw [h]
  abel

theorem readClass_standard (X : Mesh I) (u : Cocycle G A) (i : I) :
    readClass X G A i (Flow.standard X u).pack = (u.pack : H2 G A) := by
  change (((Flow.standard X u).face i).pack : H2 G A) = _
  rw [Flow.face_standard]

theorem readClass_surjective (X : Mesh I) (i : I) :
    Function.Surjective (readClass X G A i) := by
  intro u
  obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (boundaries G A) u
  obtain ⟨c, rfl⟩ := hu
  exact ⟨(Flow.standard X c).pack, readClass_standard X c i⟩

theorem Mesh.ne_of_edge {i j : I} (e : X.edge i j) : i ≠ j := by
  obtain ⟨k, t, hp⟩ := X.incident e
  intro h
  exact (List.nodup_cons.mp (X.simple hp)).1 (by simp [h])

/-- The single-face response is a circulation along that face, including
its sign on each oriented edge and its vanishing off the face boundary. -/
theorem single_face_formula [DecidableEq I] (T : flows X G A) (f : I) (a g : G)
    {i j : I} (e : X.edge i j) :
    T.val i j ⟨e⟩ (if i = f then a else 0) (if j = f then a else 0) g -
      T.val i j ⟨e⟩ 0 0 g =
    (if i = f then (read X G A f T).val a g else 0) -
      (if j = f then (read X G A f T).val a g else 0) := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨F, rfl⟩ := hT
  change F.J i j (if i = f then a else 0) (if j = f then a else 0) g -
      F.J i j 0 0 g =
    (if i = f then F.N f a g else 0) - (if j = f then F.N f a g else 0)
  have term : ∀ k : I, F.N k (if k = f then a else 0) g =
      (if k = f then F.N f a g else 0) := by
    intro k
    by_cases h : k = f
    · simp [h]
    · simp [h, Flow.N, resp]
  rw [F.split e, term, term]
  abel

/-- On an oriented edge the two incident faces contribute with opposite signs. -/
theorem standard_formula (X : Mesh I) (u : Cocycle G A) {i j : I}
    (e : X.edge i j) (v : I → G) (g : G) :
    (Flow.standard X u).table i j ⟨e⟩ (v i) (v j) g = u.val (v i) g - u.val (v j) g :=
  rfl

variable [Finite G] [IsAddTorsionFree A]

/-- Having zero bar class is exactly removal by face decorations. -/
theorem decorations_ker (X : Mesh I) (i : I) :
    decorations X G A = (readClass X G A i).ker := by
  ext T
  rw [AddMonoidHom.mem_ker]
  change _ ↔ ((read X G A i T : cycles G A) : H2 G A) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨fun a => l i a - l i 0, sub_self _, ?_⟩
    intro a g
    let j := X.nbr i
    change ((l i a - l i (a + g)) - (l j 0 - l j (0 + g))) -
      ((l i 0 - l i (0 + g)) - (l j 0 - l j (0 + g))) =
      (l i a - l i 0) + (l i g - l i 0) - (l i (a + g) - l i 0)
    rw [zero_add]
    abel
  · obtain ⟨T, hT⟩ := T
    obtain ⟨F, rfl⟩ := hT
    intro h
    obtain ⟨B, hb, _, hz⟩ := (F.trivial_iff i).mpr h
    refine ⟨fun j a => -resp X B j a, ?_⟩
    apply Subtype.ext
    funext j k e a b g
    change (-resp X B j a - -resp X B j (a + g)) -
      (-resp X B k b - -resp X B k (b + g)) = F.J j k a b g
    have h' := hz j k e.down a b g
    rw [hb.split e.down a b, hb.split e.down (a + g) (b + g)] at h'
    symm
    rw [← sub_eq_zero]
    apply Eq.trans _ h'.symm
    abel

/-- Classification using precisely the subgroup generated in Theorem 4.1
by decorations supported on individual faces. -/
noncomputable def classification [Finite I] (X : Mesh I) (i : I) :
    (flows X G A) ⧸ (AddSubgroup.closure (SingleFace X G A)) ≃+ H2 G A :=
  QuotientAddGroup.liftEquiv _ (readClass_surjective X i)
    (generated_by_single_faces.symm.trans (decorations_ker X i))

abbrev FlowClasses (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] :=
  (flows X G A) ⧸ (AddSubgroup.closure (SingleFace X G A))

theorem classification_apply [Finite I] (i : I) (T : flows X G A) :
    classification X i (T : FlowClasses X G A) = readClass X G A i T := rfl

theorem classification_independent [Finite I] (i j : I) :
    classification (G := G) (A := A) X i = classification X j := by
  apply AddEquiv.ext
  intro x
  obtain ⟨T, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact readClass_independent T i j

/-- The inverse sends a cocycle to the standard boundary circulations. -/
theorem classification_symm [Finite I] (i : I) (u : Cocycle G A) :
    (classification X i).symm (u.pack : H2 G A) =
      ((Flow.standard X u).pack : FlowClasses X G A) := by
  apply (classification X i).injective
  rw [AddEquiv.apply_symm_apply, classification_apply, readClass_standard]

/-- Vanishing on one edge, for all labels and group elements, suffices. -/
theorem single_edge_detection [Finite I] (T : flows X G A) {i j : I}
    (e : X.edge i j) (h : ∀ a b g, T.val i j ⟨e⟩ a b g = 0) :
    (T : FlowClasses X G A) = 0 := by
  apply (classification X i).injective
  rw [map_zero, classification_apply]
  obtain ⟨T, hT⟩ := T
  obtain ⟨F, rfl⟩ := hT
  have hz : read X G A i F.pack = 0 := by
    apply Subtype.ext
    funext a g
    change F.N i a g = 0
    change ∀ a b g, F.J i j a b g = 0 at h
    rw [← F.read e a 0 g, h, h, sub_self]
  change (QuotientAddGroup.mk' (boundaries G A)) (read X G A i F.pack) = 0
  rw [hz, map_zero]

/-- The original formulation quantifies over all global labelings. -/
theorem single_edge_detection_global [Finite I] (T : flows X G A) {i j : I}
    (e : X.edge i j) (h : ∀ (v : I → G) g, T.val i j ⟨e⟩ (v i) (v j) g = 0) :
    (T : FlowClasses X G A) = 0 := by
  classical
  apply single_edge_detection T e
  intro a b g
  simpa [(Mesh.ne_of_edge e).symm] using
    h (fun k => if k = i then a else b) g

/-- Positive rational GNVW indices with multiplication written additively. -/
abbrev IndexGroup := Additive {q : ℚ // 0 < q}

/-- Theorem 4.1 with its physical coefficient group. -/
noncomputable def rationalClassification [Finite I] (G : Type*) [AddCommGroup G] [Finite G]
    (X : Mesh I) (i : I) :
    FlowClasses X G IndexGroup ≃+ H2 G IndexGroup :=
  classification X i

#print axioms PolyFlow.rationalClassification
#print axioms PolyFlow.classification_symm
#print axioms PolyFlow.classification_independent
#print axioms PolyFlow.single_face_formula
#print axioms PolyFlow.single_edge_detection_global

end PolyFlow
