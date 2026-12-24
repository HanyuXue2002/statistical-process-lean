import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Conservation at polygonal vertices

This extends the two-face argument in
output/pdf/qca-compatible-patches/lean/LocalFlow.lean to arbitrary vertex valence.
The faces of the cellulation are indexed by I. At a vertex the cyclic list is
i, j, (the entries of t), k, i. The mesh records the two incidence connectivity
properties used in the proof. It does not require a triangulation of the dual.
-/

namespace PolyFlow

variable {I G A : Type*}

def IsArc (edge : I → I → Prop) (k : I) : I → List I → Prop
  | j, [] => edge j k
  | j, l :: t => edge j l ∧ IsArc edge k l t

/-- Incidence data of a polygonal cellulation. Record all oriented corners of
every vertex, so the relation of consecutive neighbors around a face is connected. -/
structure Mesh (I : Type*) where
  edge : I → I → Prop
  polygon : I → I → I → List I → Prop
  rev : ∀ {i j}, edge i j → edge j i
  sides : ∀ {i j k t}, polygon i j k t → edge i j ∧ IsArc edge k j t ∧ edge i k
  simple : ∀ {i j k t}, polygon i j k t → (i :: j :: k :: t).Nodup
  incident : ∀ {i j}, edge i j → ∃ k t, polygon i j k t
  nbr : I → I
  adj : ∀ i, edge i (nbr i)
  connected : ∀ (P : I → Prop), (∀ i j, edge i j → P i → P j) → ∀ i j, P i → P j
  link : ∀ i (P : I → Prop), (∀ j k, (∃ t, polygon i j k t) → P j → P k) →
    ∀ j k, edge i j → edge i k → P j → P k

variable [AddCommGroup G] [AddCommGroup A] {X : Mesh I}

/-- Signed sum along the rest of the polygon, from j to k. -/
def arc (B : I → I → G → G → A) (v : I → G) (k : I) : I → List I → A
  | j, [] => B j k (v j) (v k)
  | j, l :: t => B j l (v j) (v l) + arc B v k l t

omit [AddCommGroup G] in
theorem arc_potential (u : I → G → A) (v : I → G) (k j : I) (t : List I) :
    arc (fun i j a b => u i a - u j b) v k j t = u j (v j) - u k (v k) := by
  induction t generalizing j with
  | nil => rfl
  | cons l t ih => rw [arc, ih]; abel

/-- The ordinary signed vertex equation, with the label of the corner i
written separately. The other arc never visits i by Mesh.simple. -/
structure Conserved (X : Mesh I) (B : I → I → G → G → A) : Prop where
  flip : ∀ {i j}, X.edge i j → ∀ a b, B j i b a = - B i j a b
  balance : ∀ {i j k t}, X.polygon i j k t → ∀ (a : G) (v : I → G),
    B i j a (v j) + arc B v k j t = B i k a (v k)

omit [AddCommGroup G] in
theorem conservedPotential (X : Mesh I) (u : I → G → A) :
    Conserved X (fun i j a b => u i a - u j b) where
  flip := by intros; abel
  balance := by
    intro i j k t hp a v
    rw [arc_potential]
    abel

/-- Response to changing just one face, computed at the chosen neighbor. -/
def resp (X : Mesh I) (B : I → I → G → G → A) (i : I) (a : G) : A :=
  B i (X.nbr i) a 0 - B i (X.nbr i) 0 0

namespace Conserved
variable {B : I → I → G → G → A} (h : Conserved X B)
include h

theorem along {i j k : I} (t : ∃ l, X.polygon i j k l) (a b c : G) :
    B i j a b - B i j 0 b = B i k a c - B i k 0 c := by
  classical
  obtain ⟨l, hp⟩ := t
  have hne : k ≠ j := by
    intro he
    have hmem := (List.nodup_cons.mp (List.nodup_cons.mp (X.simple hp)).2).1
    exact hmem (by simp [he])
  let v : I → G := fun x => if x = j then b else c
  have h₁ := h.balance hp a v
  have h₂ := h.balance hp 0 v
  have hj : v j = b := by simp [v]
  have hk : v k = c := by simp [v, hne]
  rw [hj, hk] at h₁ h₂
  rw [← h₁, ← h₂]
  abel

theorem read {i j : I} (e : X.edge i j) (a b : G) :
    B i j a b - B i j 0 b = resp X B i a := by
  let P := fun k => B i k a 0 - B i k 0 0 = resp X B i a
  have step : ∀ u v, (∃ l, X.polygon i u v l) → P u → P v := by
    intro u v t hu
    show B i v a 0 - B i v 0 0 = _
    rw [← h.along t a 0 0]
    exact hu
  have hj : P j := X.link i P step (X.nbr i) j (X.adj i) e rfl
  obtain ⟨k, t⟩ := X.incident e
  rw [h.along t a b 0, ← h.along t a 0 0]
  exact hj

theorem split {i j : I} (e : X.edge i j) (a b : G) :
    B i j a b = B i j 0 0 + resp X B i a - resp X B j b := by
  rw [← h.read e a b, ← h.read (X.rev e) b 0, h.flip e 0 b, h.flip e 0 0]
  abel

end Conserved

/-- A local flow, including its global constant-label translation law. -/
structure Flow (X : Mesh I) (G A : Type*) [AddCommGroup G] [AddCommGroup A] where
  J : I → I → G → G → G → A
  cons : ∀ g, Conserved X (fun i j a b => J i j a b g)
  law : ∀ {i j}, X.edge i j → ∀ a b g h,
    J i j a b g + J i j (a + g) (b + g) h = J i j a b (g + h)

/-- Normalized inhomogeneous two-cocycles for the trivial action. -/
structure Cocycle (G A : Type*) [AddCommGroup G] [AddCommGroup A] where
  val : G → G → A
  zero_left : ∀ g, val 0 g = 0
  zero_right : ∀ a, val a 0 = 0
  assoc : ∀ a g h, val a g + val (a + g) h = val g h + val a (g + h)

def Cohomologous (u v : Cocycle G A) : Prop :=
  ∃ l : G → A, l 0 = 0 ∧ ∀ a g, v.val a g = u.val a g + (l a + l g - l (a + g))

namespace Cohomologous
variable {u v w : Cocycle G A}

theorem refl (u : Cocycle G A) : Cohomologous u u :=
  ⟨fun _ => 0, rfl, by intros; simp⟩

theorem symm (h : Cohomologous u v) : Cohomologous v u := by
  obtain ⟨l, h0, hl⟩ := h
  refine ⟨fun g => -l g, by simp [h0], ?_⟩
  intro a g
  dsimp only
  rw [hl]
  abel

theorem trans (h : Cohomologous u v) (k : Cohomologous v w) : Cohomologous u w := by
  obtain ⟨l, h0, hl⟩ := h
  obtain ⟨m, k0, hm⟩ := k
  refine ⟨fun g => l g + m g, by simp [h0, k0], ?_⟩
  intro a g
  dsimp only
  rw [hm, hl]
  abel

end Cohomologous

namespace Flow
variable (F : Flow X G A)

def N (i : I) (a g : G) : A := resp X (fun u v x y => F.J u v x y g) i a

theorem read {i j : I} (e : X.edge i j) (a b g : G) :
    F.J i j a b g - F.J i j 0 b g = F.N i a g :=
  (F.cons g).read e a b

theorem split {i j : I} (e : X.edge i j) (a b g : G) :
    F.J i j a b g = F.J i j 0 0 g + F.N i a g - F.N j b g :=
  (F.cons g).split e a b

theorem zero_step {i j : I} (e : X.edge i j) (a b : G) : F.J i j a b 0 = 0 := by
  have H := F.law e a b 0 0
  simpa using H

theorem assoc (i : I) (a g h : G) :
    F.N i a g + F.N i (a + g) h = F.N i g h + F.N i a (g + h) := by
  let j := X.nbr i
  have e : X.edge i j := X.adj i
  rw [← F.read e a 0 g, ← F.read e (a + g) g h, ← F.read e g g h,
      ← F.read e a 0 (g + h), ← F.law e a 0 g h, ← F.law e 0 0 g h]
  simp only [zero_add]
  abel

def face (i : I) : Cocycle G A where
  val := F.N i
  zero_left := by intro g; simp [N, resp]
  zero_right := by intro a; simp [N, resp, F.zero_step (X.adj i)]
  assoc := F.assoc i

theorem seam {i j : I} (e : X.edge i j) (g h : G) :
    F.N i g h - F.N j g h = F.J i j 0 0 (g + h) - (F.J i j 0 0 g + F.J i j 0 0 h) := by
  rw [← F.law e 0 0 g h]
  simp only [zero_add]
  rw [F.split e g g h]
  abel

theorem adjacent {i j : I} (e : X.edge i j) : Cohomologous (F.face i) (F.face j) := by
  refine ⟨fun g => F.J i j 0 0 g, F.zero_step e 0 0, ?_⟩
  intro a g
  change F.N j a g = F.N i a g + _
  rw [sub_eq_iff_eq_add.mp (F.seam e a g)]
  abel

theorem sameClass (i j : I) : Cohomologous (F.face i) (F.face j) := by
  apply X.connected (fun k => Cohomologous (F.face i) (F.face k)) _ i j (Cohomologous.refl _)
  intro u v e h
  exact h.trans (F.adjacent e)

/-- Standard representative of any normalized cocycle. -/
def standard (X : Mesh I) (u : Cocycle G A) : Flow X G A where
  J := fun i j a b g => u.val a g - u.val b g
  cons := by
    intro g
    exact conservedPotential X (fun _ a => u.val a g)
  law := by
    intro i j e a b g h
    calc
      _ = (u.val a g + u.val (a + g) h) - (u.val b g + u.val (b + g) h) := by abel
      _ = _ := by rw [u.assoc, u.assoc b]; abel

@[simp] theorem face_standard (X : Mesh I) (u : Cocycle G A) (i : I) :
    (standard X u).face i = u := by
  have ext : ∀ v w : Cocycle G A, v.val = w.val → v = w := by
    rintro ⟨v, _, _, _⟩ ⟨w, _, _, _⟩ h
    cases h
    rfl
  apply ext
  funext a g
  simp [face, N, resp, standard, u.zero_left]

/-- We require conservation of the basis change itself, not just its translated difference. -/
def Gauge (F H : Flow X G A) : Prop :=
  ∃ B : I → I → G → G → A, Conserved X B ∧
    (∀ u v, X.edge u v → B u v 0 0 = 0) ∧
    ∀ i j, X.edge i j → ∀ a b g,
      H.J i j a b g = B i j a b + F.J i j a b g - B i j (a + g) (b + g)

variable {F} {H : Flow X G A}

theorem gauge_preserves (q : Gauge F H) (i : I) : Cohomologous (F.face i) (H.face i) := by
  obtain ⟨B, hb, _, h⟩ := q
  refine ⟨resp X B i, by simp [resp], ?_⟩
  intro a g
  change H.N i a g = F.N i a g + _
  let j := X.nbr i
  have e : X.edge i j := X.adj i
  rw [← H.read e a 0 g, ← F.read e a 0 g, h i j e, h i j e]
  simp only [zero_add]
  rw [← hb.read e a 0, ← hb.read e g g, ← hb.read e (a + g) g]
  abel

variable [Finite G] [IsAddTorsionFree A]

private theorem hom_zero (f : G → A) (hf : ∀ a b, f (a + b) = f a + f b) (g : G) :
    f g = 0 := by
  let φ := AddMonoidHom.mk' f hf
  change φ g = 0
  apply nsmul_right_injective (M := A) (addOrderOf_pos g).ne'
  change addOrderOf g • φ g = addOrderOf g • (0 : A)
  rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero, smul_zero]

/-- Once the responses match up to coboundaries, the constant edge terms are forced. -/
theorem constant_terms (l : I → G → A)
    (hl : ∀ i a g, H.N i a g = F.N i a g + (l i a + l i g - l i (a + g)))
    {i j : I} (e : X.edge i j) (g : G) :
    H.J i j 0 0 g = F.J i j 0 0 g - (l i g - l j g) := by
  let f : G → A := fun x => H.J i j 0 0 x - (F.J i j 0 0 x - (l i x - l j x))
  have step (P : Flow X G A) (a b : G) :
      P.J i j 0 0 (a + b) =
      P.N i a b - P.N j a b + (P.J i j 0 0 a + P.J i j 0 0 b) :=
    (eq_sub_iff_add_eq.mp (P.seam e a b)).symm
  have add : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    dsimp only [f]
    rw [step H, step F, hl, hl]
    abel
  exact sub_eq_zero.mp (hom_zero f add g)

/-- The correcting table is a difference of local face functions. -/
theorem gauge_of_all (q : ∀ i, Cohomologous (F.face i) (H.face i)) : Gauge F H := by
  let l : I → G → A := fun i => Classical.choose (q i)
  have hl : ∀ i a g, H.N i a g = F.N i a g + (l i a + l i g - l i (a + g)) :=
    fun i => (Classical.choose_spec (q i)).2
  have hl0 : ∀ i, l i 0 = 0 := fun i => (Classical.choose_spec (q i)).1
  refine ⟨fun i j a b => l i a - l j b, ?_, ?_, ?_⟩
  · exact conservedPotential X l
  · intro i j _
    exact (sub_eq_zero.mpr ((hl0 i).trans (hl0 j).symm))
  · intro i j e a b g
    dsimp only
    rw [H.split e a b g, F.split e a b g, constant_terms l hl e g, hl, hl]
    abel

/-- Complete invariant at any single face. -/
theorem gauge_iff (i : I) :
    Gauge F H ↔ Cohomologous (F.face i) (H.face i) := by
  refine ⟨fun q => gauge_preserves q i, fun q => gauge_of_all ?_⟩
  intro j
  exact ((F.sameClass j i).trans q).trans (H.sameClass i j)

theorem normal_form (F : Flow X G A) (i : I) :
    Gauge F (standard X (F.face i)) := by
  rw [gauge_iff i, face_standard]
  exact Cohomologous.refl _

/-- Vanishing test in terms of an actual, conserved edge table B. -/
theorem trivial_iff (F : Flow X G A) (i : I) :
    (∃ B : I → I → G → G → A, Conserved X B ∧
    (∀ u v, X.edge u v → B u v 0 0 = 0) ∧
      ∀ u v, X.edge u v → ∀ a b g,
        0 = B u v a b + F.J u v a b g - B u v (a + g) (b + g)) ↔
    (∃ l : G → A, l 0 = 0 ∧ ∀ a g, F.N i a g = l a + l g - l (a + g)) := by
  let zeroC : Cocycle G A :=
    ⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have h : Gauge F (standard X zeroC) ↔ Cohomologous zeroC (F.face i) := by
    rw [gauge_iff i, face_standard]
    exact ⟨fun p => p.symm, fun p => p.symm⟩
  simpa only [Gauge, standard, zeroC, Cohomologous, face, sub_zero, zero_add] using h

end Flow

end PolyFlow
