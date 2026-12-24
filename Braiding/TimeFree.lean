import Braiding.TimeAlt
import Mathlib.Order.Fin.Tuple

/-!
# Free coordinates for the time labels

The arbitrary coefficients are exactly the faces containing the first time
vertex. A face missing it is recovered from the boundary equation on its
cone. The formula also covers vertices: the opposite endpoint of an edge is
its boundary plus the initial vertex.
-/

noncomputable section
namespace Braiding.Time.Free

variable {C D : Complex} {k s t : ℕ}

/-- Time faces containing the initial vertex. -/
abbrev Based (k s : ℕ) := { e : Emb k s // e 0 = 0 }

/-- No equations are imposed on these coordinates. -/
abbrev Data (C : Complex) (s : ℕ) := ∀ k, Based k s → C.W k

def cone (e : Emb k s) (h : e 0 ≠ 0) : Based (k+1) s :=
  let f : Fin (k+2) → Fin (s+1) := Fin.cons 0 e
  have hf : StrictMono f := Fin.strictMono_cons.mpr
    ⟨fun i => lt_of_lt_of_le (Fin.pos_of_ne_zero h) (e.monotone (Fin.zero_le i)),
      e.strictMono⟩
  ⟨OrderEmbedding.ofStrictMono f hf, rfl⟩

theorem cone_succ (e : Emb k s) (h : e 0 ≠ 0) (i : Fin (k+1)) :
    (cone e h).val i.succ = e i := by
  change Fin.cons (α := fun _ : Fin (k+2) => Fin (s+1)) (0 : Fin (s+1)) (fun j => e j) i.succ = e i
  rw [Fin.cons_succ]

def opposite (e : Emb (k+1) s) : Emb k s := (del 0).trans e

theorem opposite_ne (e : Emb (k+1) s) : opposite e 0 ≠ 0 := by
  have hh : e 0 < opposite e 0 := e.strictMono (Fin.succ_pos 0)
  exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hh)

@[simp] theorem opposite_cone (e : Emb k s) (h : e 0 ≠ 0) :
    opposite (cone e h).val = e := by
  ext i : 1
  exact cone_succ e h i

@[simp] theorem cone_opposite (e : Based (k+1) s) :
    cone (opposite e.val) (opposite_ne e.val) = e := by
  apply Subtype.ext
  ext i : 1
  cases i using Fin.cases with
  | zero => exact (cone (opposite e.val) (opposite_ne e.val)).property.trans e.property.symm
  | succ j => exact cone_succ (opposite e.val) (opposite_ne e.val) j

/-- All non-opposite facets of a based simplex are themselves based. -/
def side (e : Based (k+1) s) (i : Fin (k+1)) : Based k s :=
  ⟨(del i.succ).trans e.val, by
    change e.val (i.succ.succAbove 0) = 0
    rw [Fin.succ_succAbove_zero]
    exact e.property⟩

def coordinates (x : Label C s) : Data C s := fun k e => x.atFace k e.val

/-- Extension formula d c(0*e) + ∑ᵢ (−1)^i c(0*∂ᵢe), valid also for k=0. -/
def fromCone (f : Data C s) (e : Based (k+1) s) : C.W k :=
  C.d k (f (k+1) e) + alt (fun i => f k (side e i))

def fill (f : Data C s) (k : ℕ) (e : Emb k s) : C.W k :=
  if h : e 0 = 0 then f k ⟨e,h⟩ else fromCone f (cone e h)

@[simp] theorem fill_based (f : Data C s) (e : Based k s) :
    fill f k e.val = f k e := by
  rw [fill, dite_eq_left e.property]

theorem fill_other (f : Data C s) (e : Emb k s) (h : e 0 ≠ 0) :
    fill f k e = fromCone f (cone e h) := by
  rw [fill, dite_eq_right h]

theorem fill_opposite (f : Data C s) (e : Based (k+1) s) :
    fill f k (opposite e.val) = fromCone f e := by
  rw [fill_other _ _ (opposite_ne _), cone_opposite]

theorem fill_vertex (f : Data C s) (e : Based 1 s) :
    fill f 0 (opposite e.val) = C.d 0 (f 1 e) + f 0 (side e 0) := by
  rw [fill_opposite, fromCone]
  simp [alt]

/-- The defining equations on the based faces suffice. -/
def Compatible (x : ∀ k, Emb k s → C.W k) (e : Emb (k+1) s) : Prop :=
  C.d k (x (k+1) e) = alt (fun i => x k ((del i).trans e))

theorem based_compat (f : Data C s) (e : Based (k+1) s) :
    Compatible (C:=C) (fill f) e.val := by
  unfold Compatible
  rw [alt_succ]
  change C.d k (fill f (k+1) e.val) =
    fill f k (opposite e.val) - alt (fun i => fill f k (side e i).val)
  simp only [fill_based, fill_opposite, fromCone, add_sub_cancel_right]

/-- Apply d² = 0 to the cone, then use the alternating square on that cone.
The only unverified equation is on the opposite face. -/
theorem compat_opposite (x : ∀ k, Emb k s → C.W k) (e : Based (k+2) s)
    (base : Compatible (C:=C) x e.val)
    (sides : ∀ i, Compatible (C:=C) x (side e i).val) :
    Compatible (C:=C) x (opposite e.val) := by
  have h := C.dd k (x (k+2) e.val)
  unfold Compatible at base sides ⊢
  rw [base, alt_succ, map_sub, map_alt, sub_eq_zero] at h
  have h' : C.d k (x (k+1) (opposite e.val)) =
      alt (fun i => C.d k (x (k+1) (side e i).val)) := h
  have aa := alt_alt_zero (x k) e.val
  rw [alt_succ, sub_eq_zero] at aa
  rw [h']
  unfold opposite
  rw [aa]
  exact congrArg alt (funext sides)

theorem compat_of_based (x : ∀ k, Emb k s → C.W k)
    (base : ∀ k (e : Based (k+1) s), Compatible (C:=C) x e.val)
    (k) (e : Emb (k+1) s) : Compatible (C:=C) x e := by
  by_cases h : e 0 = 0
  · exact base k ⟨e,h⟩
  · have e' := compat_opposite (C:=C) x (cone e h) (base _ _) (fun _ => base _ _)
    rw [opposite_cone] at e'
    exact e'

def build (f : Data C s) : Label C s where
  atFace := fill f
  compat := compat_of_based (C:=C) (fill f) (fun _ => based_compat f)

@[simp] theorem coordinates_build (f : Data C s) : coordinates (build f) = f :=
  funext fun _ => funext (fill_based f)

theorem at_opposite (x : Label C s) (e : Based (k+1) s) :
    x.atFace k (opposite e.val) = fromCone (coordinates x) e := by
  have h := x.compat k e.val
  rw [alt_succ] at h
  exact (eq_sub_iff_add_eq.mp h).symm

@[simp] theorem build_coordinates (x : Label C s) : build (coordinates x) = x := by
  apply Label.ext
  intro k e
  change fill (coordinates x) k e = _
  by_cases h : e 0 = 0
  · exact fill_based _ ⟨e,h⟩
  · rw [fill_other _ _ h, ← at_opposite, opposite_cone]

/-- Actual bijection of time labels and the independent based-face entries. -/
def equiv (C : Complex) (s : ℕ) : Label C s ≃ Data C s where
  toFun := coordinates
  invFun := build
  left_inv := build_coordinates
  right_inv := coordinates_build

theorem free_specification (f : Data C s) :
    ∃! x : Label C s, ∀ k (e : Based k s), x.atFace k e.val = f k e := by
  exact ⟨build f, fun _ => fill_based f, fun y hy =>
    (equiv C s).injective ((funext fun k => funext (hy k)).trans (coordinates_build f).symm)⟩

/- Coefficient maps that commute with the differential include spatial
restriction maps. The following conclusions are equalities of labels, not
only equalities in a quotient. -/
variable (φ : ∀ k, C.W k →+ D.W k)
  (comm : ∀ k a, D.d k (φ (k+1) a) = φ k (C.d k a))

def mapData (f : Data C s) : Data D s := fun k e => φ k (f k e)

def mapLabel (comm : ∀ k a, D.d k (φ (k+1) a) = φ k (C.d k a))
    (x : Label C s) : Label D s where
  atFace k e := φ k (x.atFace k e)
  compat k e := by rw [comm, x.compat, map_alt]

theorem coordinates_map (x : Label C s) :
    coordinates (mapLabel φ comm x) = mapData φ (coordinates x) := rfl

theorem build_map (f : Data C s) :
    build (mapData φ f) = mapLabel φ comm (build f) := by
  apply (equiv D s).injective
  change coordinates (build (mapData φ f)) = coordinates (mapLabel φ comm (build f))
  rw [coordinates_map, coordinates_build, coordinates_build]

include comm in
theorem fill_map (f : Data C s) (k) (e : Emb k s) :
    fill (mapData φ f) k e = φ k (fill f k e) :=
  congrArg (fun x : Label D s => x.atFace k e) (build_map φ comm f)

theorem map_restrict (x : Label C s) (u : Emb t s) :
    (mapLabel φ comm x).restrict u = mapLabel φ comm (x.restrict u) := rfl

/-- For time restrictions which preserve vertex zero, free coordinates
restrict by plain precomposition, even with no chain-map assumptions. -/
def basedRestrict (u : Based t s) (f : Data C s) : Data C t :=
  fun k e => f k ⟨e.val.trans u.val, by
    change u.val (e.val 0) = 0
    rw [e.property]
    exact u.property⟩

theorem coordinates_restrict (u : Based t s) (x : Label C s) :
    coordinates (x.restrict u.val) = basedRestrict u (coordinates x) := rfl

theorem build_restrict (u : Based t s) (f : Data C s) :
    (build f).restrict u.val = build (basedRestrict u f) := by
  apply (equiv C t).injective
  change coordinates ((build f).restrict u.val) = coordinates (build (basedRestrict u f))
  rw [coordinates_restrict, coordinates_build, coordinates_build]


/-- Only finitely many time degrees occur, even for an unbounded complex. -/
theorem based_le (e : Based k s) : k ≤ s := by
  have h := Fintype.card_le_of_embedding e.val.toEmbedding
  simp only [Fintype.card_fin] at h
  exact Nat.le_of_succ_le_succ h

abbrev Short (C : Complex) (s : ℕ) := ∀ k : Fin (s+1), Based k.val s → C.W k.val

def truncate (C : Complex) (s : ℕ) : Data C s ≃ Short C s where
  toFun f k := f k.val
  invFun f k e := f ⟨k,Nat.lt_succ_of_le (based_le e)⟩ e
  left_inv _ := rfl
  right_inv _ := rfl

def finiteDegrees (C : Complex) (s : ℕ) : Label C s ≃ Short C s :=
  (equiv C s).trans (truncate C s)

/-- If chain groups are functions on sets of spatial cells, this displays
the independent coordinates as (degree, based time face, spatial cell). -/
abbrev Index (I : ℕ → Type) (s : ℕ) :=
  Σ k : Fin (s+1), Based k.val s × I k.val

def separate {I : ℕ → Type} {A : Type} (cell : ∀ k, C.W k ≃ (I k → A))
    (s : ℕ) : Label C s ≃ (Index I s → A) :=
  (finiteDegrees C s).trans {
    toFun := fun x i => cell i.1.val (x i.1 i.2.1) i.2.2
    invFun := fun f k e => (cell k.val).symm (fun i => f ⟨k,e,i⟩)
    left_inv := by
      intro x
      funext k e
      exact (cell k.val).symm_apply_apply (x k e)
    right_inv := by
      intro f
      funext i
      obtain ⟨k,e,a⟩ := i
      exact congrFun ((cell k.val).apply_symm_apply (fun i => f ⟨k,e,i⟩)) a
  }

/-- Restriction obtained from spatial chain maps forgets precisely those
independent entries outside the included cells. -/
theorem separate_natural {I J : ℕ → Type} {A : Type}
    (ci : ∀ k, C.W k ≃ (I k → A)) (cj : ∀ k, D.W k ≃ (J k → A))
    (ι : ∀ k, J k → I k)
    (proj : ∀ k v i, cj k (φ k v) i = ci k v (ι k i))
    (x : Label C s) (i : Index J s) :
    separate cj s (mapLabel φ comm x) i =
      separate ci s x ⟨i.1,i.2.1,ι i.1.val i.2.2⟩ :=
  proj i.1.val (x.atFace _ i.2.1.val) i.2.2

end Braiding.Time.Free

#print axioms Braiding.Time.Free.equiv
#print axioms Braiding.Time.Free.build_map
#print axioms Braiding.Time.Free.free_specification

#print axioms Braiding.Time.Free.separate
#print axioms Braiding.Time.Free.separate_natural
