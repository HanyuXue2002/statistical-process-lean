import Braiding.TimeFree
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Time degrees zero and one. Closed moves are inferred from the actual
image of the chain differential, and every such move can be lifted. -/

noncomputable section
namespace Braiding.Time.Free
variable {C : Complex}

def idFace (k : ℕ) : Based k k := ⟨RelEmbedding.refl _, rfl⟩

theorem initial_unique {s : ℕ} (e f : Based 0 s) : e = f := by
  apply Subtype.ext
  ext i : 1
  rw [show i = 0 by omega, e.property, f.property]

theorem unit_unique (e : Based 1 1) : e = idFace 1 := by
  apply Subtype.ext
  ext i : 1
  change e.val i = i
  have hi : e.val 0 < e.val 1 := e.val.strictMono (by decide)
  have two : ∀ j : Fin (1+1), j = 0 ∨ j = 1 := by decide
  rcases two i with hi'|hi'
  · rw [hi', e.property]
  · rw [hi']
    exact (two (e.val 1)).resolve_left (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hi))

def initialData (C : Complex) (v : C.W 0) : Data C 0
  | 0, _ => v
  | _+1, _ => 0

def vertex (C : Complex) : Label C 0 ≃ C.W 0 :=
  (equiv C 0).trans {
    toFun := fun f => f 0 (idFace 0)
    invFun := initialData C
    left_inv := by
      intro f
      funext k e
      cases k with
      | zero => exact congrArg (f 0) (initial_unique _ _)
      | succ k => have h := based_le e; omega
    right_inv := fun _ => rfl
  }

def edgeData (C : Complex) (p : C.W 0 × C.W 1) : Data C 1
  | 0, _ => p.1
  | 1, _ => p.2
  | _+2, _ => 0

def edge (C : Complex) : Label C 1 ≃ C.W 0 × C.W 1 :=
  (equiv C 1).trans {
    toFun := fun f => (f 0 (side (idFace 1) 0), f 1 (idFace 1))
    invFun := edgeData C
    left_inv := by
      intro f
      funext k e
      match k with
      | 0 => exact congrArg (f 0) (initial_unique _ _)
      | 1 => exact congrArg (f 1) (unit_unique e).symm
      | k+2 => have h := based_le e; omega
    right_inv := fun _ => rfl
  }

@[simp] theorem source (x : Label C 1) :
    vertex C (x.face 1) = (edge C x).1 := rfl

theorem target (x : Label C 1) :
    vertex C (x.face 0) = (edge C x).1 + C.d 0 (edge C x).2 := by
  change x.atFace 0 (opposite (idFace 1).val) = _
  rw [at_opposite, fromCone]
  rw [add_comm]
  simp [alt]
  <;> rfl

theorem lift_edge (v : C.W 0) (w : C.W 1) :
    ∃ x : Label C 1, vertex C (x.face 1) = v ∧ vertex C (x.face 0) = v + C.d 0 w := by
  refine ⟨(edge C).symm (v,w), ?_, ?_⟩
  · rw [source, Equiv.apply_symm_apply]
  · rw [target, Equiv.apply_symm_apply]

theorem endpoints_iff {A : Type} (f : C.W 0 → A) :
    (∀ x : Label C 1, f (vertex C (x.face 0)) = f (vertex C (x.face 1))) ↔
    ∀ v (z : (C.d 0).range), f (v+z.val) = f v := by
  constructor
  · intro h v z
    obtain ⟨w,hw⟩ := z.property
    obtain ⟨x,hx,hy⟩ := lift_edge (C:=C) v w
    have hh := h x
    rwa [hx,hy,hw] at hh
  · intro h x
    rw [source, target]
    exact h _ ⟨_,(edge C x).2,rfl⟩

/-- Criterion for the endpoint condition used in the chart. -/
theorem alt_zero_iff {A : Type} [AddCommGroup A] (f : C.W 0 → A) :
    (∀ x : Label C 1, alt (fun i => f (vertex C (x.face i))) = 0) ↔
    ∀ v (z : (C.d 0).range), f (v+z.val) = f v := by
  rw [← endpoints_iff]
  simp [alt, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero]

end Braiding.Time.Free

#print axioms Braiding.Time.Free.alt_zero_iff
