import Braiding.TimeAlt
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.Abel

/-!
# A contraction of the time nerve, also for partial observations

No global contraction is required. The old faces of a cone are lifted
by dh+hd, and the old vertices are lifted by dh plus one shared basepoint.
These choices always make the whole cone a legal label. After observation
the old faces are unchanged. This gives a local primitive for every closed
positive-degree table, including tables on the time nerve of a single patch.
-/

noncomputable section
namespace Braiding.Time

open Label
variable {C : Complex} {s k : ℕ}

private theorem alt_two {W : Type} [AddCommGroup W] (f : Fin 2 → W) :
    alt f = f 0 - f (Fin.succ (0 : Fin 1)) := by
  rw [alt_succ]
  simp [alt]

private theorem alt_map {W U : Type} [AddCommGroup W] [AddCommGroup U] {n : ℕ}
    (g : W →+ U) (f : Fin n → W) :
    alt (fun i => g (f i)) = g (alt f) := by
  exact (map_alt g f).symm

namespace ConeIndex

def old (e : Emb k s) : Emb k (s+1) := e.trans (del 0)

def join (e : Emb k s) : Emb (k+1) (s+1) :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => (e i).succ))
    (Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp e.strictMono⟩)

def vertex (i : Fin (s+1)) : Emb 0 s :=
  OrderEmbedding.ofStrictMono (fun _ => i) (fun {x y} h => by
    omega)

@[simp] theorem vertex_apply (j : Fin (s+1)) (i : Fin 1) : vertex j i = j := rfl
@[simp] theorem old_apply (e : Emb k s) (i) : old e i = (e i).succ := rfl
@[simp] theorem join_zero (e : Emb k s) : join e 0 = 0 := rfl
@[simp] theorem join_succ (e : Emb k s) (i : Fin (k+1)) :
    join e i.succ = (e i).succ := by
  change Fin.cons (α := fun _ => Fin (s+2)) (0 : Fin (s+2)) (fun i => (e i).succ) i.succ = _
  rw [Fin.cons_succ]

theorem decompose_old (e : Emb k (s+1)) (h : ∀ i, e i ≠ 0) :
    ∃ a : Emb k s, e = old a := by
  let f := fun i => (e i).pred (h i)
  have hf : StrictMono f := by
    intro i j hij
    apply Fin.succ_lt_succ_iff.mp
    simpa only [f,Fin.succ_pred] using e.strictMono hij
  refine ⟨OrderEmbedding.ofStrictMono f hf, ?_⟩
  ext i : 1
  exact (Fin.succ_pred (e i) (h i)).symm

theorem decompose (e : Emb (k+1) (s+1)) :
    (∃ a : Emb (k+1) s, e = old a) ∨ (∃ a : Emb k s, e = join a) := by
  by_cases h : e 0 = 0
  · have ht : ∀ i, ((del 0).trans e) i ≠ 0 := by
      intro i
      exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le (e 0)) (e.strictMono (Fin.succ_pos i)))
    obtain ⟨a,ha⟩ := decompose_old _ ht
    right
    refine ⟨a, ?_⟩
    ext i : 1
    cases i using Fin.cases with
    | zero => exact h
    | succ i =>
      rw [join_succ]
      exact DFunLike.congr_fun ha i
  · left
    apply decompose_old
    intro i
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm h))
      (e.monotone (Fin.zero_le i)))

theorem decompose_vertex (e : Emb 0 (s+1)) :
    (∃ a : Emb 0 s, e = old a) ∨ e = vertex 0 := by
  by_cases h : e 0 = 0
  · right
    ext i : 1
    rw [Fin.eq_zero i]
    exact h
  · left
    apply decompose_old
    intro i
    rw [Fin.eq_zero i]
    exact h

theorem drop_join (a : Emb k s) : (del 0).trans (join a) = old a := by
  ext i : 1
  exact join_succ a i

theorem del_join (a : Emb (k+1) s) (i : Fin (k+2)) :
    (del i.succ).trans (join a) = join ((del i).trans a) := by
  ext j : 1
  cases j using Fin.cases with
  | zero =>
    change join a (i.succ.succAbove 0) = _
    rw [Fin.succ_succAbove_zero, join_zero, join_zero]
  | succ j =>
    change join a (i.succ.succAbove j.succ) = _
    rw [Fin.succ_succAbove_succ, join_succ, join_succ]
    rfl

theorem restrict_old (a : Emb k s) (i : Fin (s+2)) :
    (old a).trans (del i.succ) = old (a.trans (del i)) := by
  ext j : 1
  exact Fin.succ_succAbove_succ i (a j)

theorem restrict_join (a : Emb k s) (i : Fin (s+2)) :
    (join a).trans (del i.succ) = join (a.trans (del i)) := by
  ext j : 1
  cases j using Fin.cases with
  | zero =>
    change i.succ.succAbove (join a 0) = _
    rw [join_zero, Fin.succ_succAbove_zero, join_zero]
  | succ j =>
    change i.succ.succAbove (join a j.succ) = _
    rw [join_succ, Fin.succ_succAbove_succ, join_succ]
    rfl

theorem restrict_vertex (i : Fin (s+2)) :
    (vertex 0).trans (del i.succ) = vertex 0 := by
  ext j : 1
  exact Fin.succ_succAbove_zero i

end ConeIndex


open ConeIndex

/-- A homotopy operator and the zero-degree basepoint map. The contraction
identities will only be required after observing the chosen coordinates. -/
structure Homotopy (C : Complex) where
  h : ∀ k, C.W k →+ C.W (k+1)
  P : C.W 0 →+ C.W 0

namespace Homotopy
variable (H : Homotopy C)

def base (x : Label C s) := H.P (x.atFace 0 (vertex 0))

def restored (x : Label C s) : ∀ k, Emb k s → C.W k
  | 0, e => C.d 0 (H.h 0 (x.atFace 0 e)) + H.base x
  | k+1, e => C.d (k+1) (H.h (k+1) (x.atFace (k+1) e)) + H.h k (C.d k (x.atFace (k+1) e))

open Classical in
def coord (x : Label C s) : ∀ k, Emb k (s+1) → C.W k
  | 0, e => if h : ∃ a, e = old a then H.restored x 0 h.choose else H.base x
  | k+1, e => if h : ∃ a, e = ConeIndex.join a then H.h k (x.atFace k h.choose)
      else H.restored x (k+1) ((decompose e).resolve_right h).choose

theorem coord_old (x : Label C s) (e : Emb k s) :
    H.coord x k (old e) = H.restored x k e := by
  have inj (a b : Emb k s) (he : old a = old b) : a = b := by
    ext i : 1
    exact Fin.succ_injective _ (DFunLike.congr_fun he i)
  cases k with
  | zero =>
    let h : ∃ a, old e = old a := ⟨e,rfl⟩
    rw [coord, dite_eq_left h, ← inj _ _ h.choose_spec]
  | succ k =>
    have h : ¬∃ a, old e = ConeIndex.join a := by
      rintro ⟨a,ha⟩
      exact Fin.succ_ne_zero (e 0) (DFunLike.congr_fun ha 0)
    rw [coord, dite_eq_right h]
    exact congrArg (H.restored x (k+1)) (inj _ _ ((decompose _).resolve_right h).choose_spec).symm

theorem coord_join (x : Label C s) (e : Emb k s) :
    H.coord x (k+1) (ConeIndex.join e) = H.h k (x.atFace k e) := by
  have h : ∃ a, ConeIndex.join e = ConeIndex.join a := ⟨e,rfl⟩
  have hc : e = h.choose := by
    ext i : 1
    apply Fin.succ_injective
    rw [← join_succ, ← join_succ]
    exact DFunLike.congr_fun h.choose_spec i.succ
  rw [coord, dite_eq_left h, ← hc]

theorem coord_tip (x : Label C s) :
    H.coord x 0 (vertex 0) = H.base x := by
  have h : ¬∃ a, (vertex 0 : Emb 0 (s+1)) = old a := by
    rintro ⟨a,ha⟩
    exact Fin.succ_ne_zero (a 0) (DFunLike.congr_fun ha.symm 0)
  rw [coord, dite_eq_right h]

/-- dh+hd is a chain map. In degree zero the extra constant H.base x
cancels between the two endpoints of every edge. -/
theorem restored_compat (x : Label C s) (e : Emb (k+1) s) :
    C.d k (H.restored x (k+1) e) =
      alt (fun i => H.restored x k ((del i).trans e)) := by
  rw [restored, map_add, C.dd, zero_add, x.compat]
  cases k with
  | zero =>
    rw [alt_two, alt_two, restored, restored, map_sub, map_sub]
    abel
  | succ k =>
    have split : ∀ {n} (f g : Fin n → C.W (k+1)),
        alt (fun i => f i + g i) = alt f + alt g := by
      intros
      simp [alt, smul_add, Finset.sum_add_distrib]
    simp only [restored]
    rw [split, alt_map, alt_map, alt_map, alt_map, ← x.compat, C.dd, map_zero, add_zero]

theorem coord_compat (x : Label C s) (e : Emb (k+1) (s+1)) :
    C.d k (H.coord x (k+1) e) = alt (fun i => H.coord x k ((del i).trans e)) := by
  rcases decompose e with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · rw [H.coord_old, H.restored_compat]
    apply congrArg alt
    funext i
    exact (H.coord_old x ((del i).trans a)).symm
  · rw [H.coord_join, alt_succ, drop_join, H.coord_old]
    cases k with
    | zero =>
      have ht : (del (Fin.succ (0 : Fin 1))).trans (ConeIndex.join a) = vertex 0 := by
        ext i : 1
        rw [Fin.eq_zero i]
        rfl
      have one (f : Fin (0+1) → C.W 0) : alt f = f 0 := by
        change alt (k:=1) f = f 0
        simp [alt]
      rw [restored, one, ht, H.coord_tip, add_sub_cancel_right]
    | succ k =>
      simp only [del_join, H.coord_join, restored]
      rw [alt_map, ← x.compat, add_sub_cancel_right]

def cone (x : Label C s) : Label C (s+1) where
  atFace := H.coord x
  compat _ e := H.coord_compat x e


/-- Equality of the observations on one fixed spatial simplex. The homotopy
identities, including P d = 0, are required only modulo this relation. -/
structure Local (r : ∀ k, C.W k → C.W k → Prop) : Prop where
  equiv : ∀ k, Equivalence (r k)
  add : ∀ k {a b c d}, r k a b → r k c d → r k (a+c) (b+d)
  h_loc : ∀ k {a b}, r k a b → r (k+1) (H.h k a) (H.h k b)
  P_loc : ∀ {a b}, r 0 a b → r 0 (H.P a) (H.P b)
  Pd : ∀ x, r 0 (H.P (C.d 0 x)) 0
  zero : ∀ x, r 0 (C.d 0 (H.h 0 x) + H.P x) x
  succ : ∀ k x, r (k+1) (C.d (k+1) (H.h (k+1) x) + H.h k (C.d k x)) x

def Agree (r : ∀ k, C.W k → C.W k → Prop) (x y : Label C s) : Prop :=
  ∀ k e, r k (x.atFace k e) (y.atFace k e)


namespace Local
variable {H} {r : ∀ k, C.W k → C.W k → Prop} (l : H.Local r)
include l

/-- All vertices in a time simplex lie in the same observed branch. -/
theorem base_eq (x : Label C s) (e : Emb 0 s) :
    r 0 (H.base x) (H.P (x.atFace 0 e)) := by
  by_cases h : e 0 = 0
  · have he : e = vertex 0 := by
      ext i : 1
      rw [Fin.eq_zero i]
      exact h
    rw [he]
    exact (l.equiv 0).refl _
  let f : Fin 2 → Fin (s+1) := Fin.cons 0 e
  have hf : StrictMono f := Fin.strictMono_cons.mpr
    ⟨fun i => lt_of_lt_of_le (Fin.pos_of_ne_zero h) (e.monotone (Fin.zero_le i)), e.strictMono⟩
  let a : Emb 1 s := OrderEmbedding.ofStrictMono f hf
  have he : (del 0).trans a = e := by
    ext i : 1
    change Fin.cons (α := fun _ => Fin (s+1)) (0 : Fin (s+1)) (fun j => e j) i.succ = e i
    rw [Fin.cons_succ]
  have hb : (del (Fin.succ (0 : Fin 1))).trans a = vertex 0 := by
    ext i : 1
    rw [Fin.eq_zero i]
    rfl
  have hx := x.compat 0 a
  rw [alt_two, he, hb] at hx
  have hq := l.add 0 (l.Pd (x.atFace 1 a)) ((l.equiv 0).refl (H.base x))
  rw [hx,map_sub,zero_add] at hq
  unfold base at hq
  rw [sub_add_cancel] at hq
  exact (l.equiv 0).symm hq

theorem old_eq (x : Label C s) (k : ℕ) (a : Emb k s) :
    r k (H.coord x k (old a)) (x.atFace k a) := by
  rw [H.coord_old]
  cases k with
  | zero =>
    rw [restored]
    exact (l.equiv 0).trans (l.add 0 ((l.equiv 0).refl _) (l.base_eq x a)) (l.zero _)
  | succ k => exact l.succ k _

theorem face_zero (x : Label C s) : Agree r ((H.cone x).face 0) x :=
  fun k e => l.old_eq x k e

theorem face_succ (x : Label C (s+1)) (i : Fin (s+2)) :
    Agree r ((H.cone x).face i.succ) (H.cone (x.face i)) := by
  have old_case (k : ℕ) (a : Emb k s) :
      r k (H.coord x k ((old a).trans (del i.succ))) (H.coord (x.face i) k (old a)) := by
    rw [restrict_old]
    exact (l.equiv k).trans (l.old_eq x k (a.trans (del i)))
      ((l.equiv k).symm (l.old_eq (x.face i) k a))
  intro k e
  change r k (H.coord x k (e.trans (del i.succ))) (H.coord (x.face i) k e)
  cases k with
  | zero =>
    rcases decompose_vertex e with ⟨a,rfl⟩ | rfl
    · exact old_case 0 a
    · rw [restrict_vertex, H.coord_tip, H.coord_tip]
      exact l.base_eq x ((vertex 0).trans (del i))
  | succ k =>
    rcases decompose e with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact old_case _ a
    · rw [restrict_join, H.coord_join, H.coord_join]
      exact (l.equiv _).refl _

theorem cone_local {x y : Label C s} (h : Agree r x y) :
    Agree r (H.cone x) (H.cone y) := by
  have old_case (k : ℕ) (a : Emb k s) :
      r k (H.coord x k (old a)) (H.coord y k (old a)) :=
    (l.equiv k).trans (l.old_eq x k a) ((l.equiv k).trans (h k a)
      ((l.equiv k).symm (l.old_eq y k a)))
  intro k e
  change r k (H.coord x k e) (H.coord y k e)
  cases k with
  | zero =>
    rcases decompose_vertex e with ⟨a,rfl⟩ | rfl
    · exact old_case _ a
    · rw [H.coord_tip, H.coord_tip]
      exact l.P_loc (h _ _)
  | succ k =>
    rcases decompose e with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact old_case _ a
    · rw [H.coord_join, H.coord_join]
      exact l.h_loc _ (h _ _)

theorem primitive {Q : Type} [AddCommGroup Q] (f : Label C (s+1) → Q)
    (locality : ∀ x y, Agree r x y → f x = f y)
    (closed : ∀ x : Label C (s+2), alt (fun i => f (x.face i)) = 0)
    (x : Label C (s+1)) :
    alt (fun i => f (H.cone (x.face i))) = f x := by
  have he := closed (H.cone x)
  rw [alt_succ, locality _ _ (l.face_zero x)] at he
  refine Eq.trans ?_ (sub_eq_zero.mp he).symm
  apply congrArg alt
  funext i
  exact (locality _ _ (l.face_succ x i)).symm

theorem time_exact {Q : Type} [AddCommGroup Q] (f : Label C (s+1) → Q)
    (locality : ∀ x y, Agree r x y → f x = f y)
    (closed : ∀ x : Label C (s+2), alt (fun i => f (x.face i)) = 0) :
    ∃ g : Label C s → Q, (∀ x y, Agree r x y → g x = g y) ∧
      ∀ x, alt (fun i => g (Label.face i x)) = f x :=
  ⟨fun x => f (H.cone x), fun _ _ h => locality _ _ (l.cone_local h), l.primitive f locality closed⟩

end Local


/-- The strict identities on the whole complex are a special case. -/
def Strict : Prop := H.Local (fun _ => Eq)

theorem strict_of_identities
    (pd : ∀ x, H.P (C.d 0 x) = 0)
    (zero : ∀ x, C.d 0 (H.h 0 x) + H.P x = x)
    (succ : ∀ k x, C.d (k+1) (H.h (k+1) x) + H.h k (C.d k x) = x) : H.Strict :=
  ⟨fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩,
    fun _ {_ _ _ _} ha hb => congrArg₂ (· + ·) ha hb,
    fun k {_ _} ha => congrArg (H.h k) ha, fun {_ _} ha => congrArg H.P ha, pd, zero, succ⟩

theorem face_zero (l : H.Strict) (x : Label C s) : (H.cone x).face 0 = x :=
  Label.ext (Local.face_zero l x)

theorem face_succ (l : H.Strict) (x : Label C (s+1)) (i : Fin (s+2)) :
    (H.cone x).face i.succ = H.cone (x.face i) :=
  Label.ext (Local.face_succ l x i)

theorem time_exact (l : H.Strict) {Q : Type} [AddCommGroup Q] (f : Label C (s+1) → Q)
    (closed : ∀ x : Label C (s+2), alt (fun i => f (x.face i)) = 0) :
    ∃ g : Label C s → Q, ∀ x, alt (fun i => g (Label.face i x)) = f x :=
  ⟨fun x => f (H.cone x), Local.primitive l f (fun _ _ h => congrArg f (Label.ext h)) closed⟩

end Homotopy
end Braiding.Time
