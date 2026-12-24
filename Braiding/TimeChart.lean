import Braiding.TimeTable
import Braiding.TimeFreeEndpoints

/-! Concrete degree-zero chart for the classification of time-nerve tables.
The spatial map is the ordered simplicial coboundary. Its incidence signs
are inherited from the ambient total order. -/

noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain Descent Free

variable {C : Complex} {V : Type} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem same_vertex (R : View C V) (I : Finset V) (x y : Label C 0) :
    R.Same I x y ↔ R.sees 0 I (vertex C x) (vertex C y) := by
  constructor
  · exact fun h => h 0 (idFace 0).val
  · intro h k e
    let e' : Based k 0 := ⟨e, by omega⟩
    have hk : k = 0 := Nat.eq_zero_of_le_zero (based_le e')
    subst k
    have he : e = (idFace 0).val := congrArg Subtype.val (initial_unique e' (idFace 0))
    rw [he]
    exact h

variable (R : View C V) (X : AbstractSimplicialComplex V) (Q : Type) [AddCommGroup Q]

def asFun (r) : Cochain X r Q ≃+ (Simplex X r → Q) := Finsupp.addEquivFunOnFinite

def incidence (r) : (Simplex X r → Q) →+ (Simplex X (r+1) → Q) :=
  (asFun X Q (r+1)).toAddMonoidHom.comp
    ((coboundary X r).toAddMonoidHom.comp (asFun X Q r).symm.toAddMonoidHom)

def readZero (r) : R.E X Q r 0 →+ C.W 0 → Simplex X r → Q where
  toFun f a := asFun X Q r (f.val ((vertex C).symm a))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem readZero_space (r) (f : R.E X Q r 0) (a : C.W 0) :
    R.readZero X Q (r+1) ((R.tables X Q).h r 0 f) a =
      incidence X Q r (R.readZero X Q r f a) := by
  change asFun X Q (r+1) (coboundary X r (f.val ((vertex C).symm a))) =
    asFun X Q (r+1) (coboundary X r ((asFun X Q r).symm
      (asFun X Q r (f.val ((vertex C).symm a)))))
  rw [AddEquiv.symm_apply_apply]

theorem readZero_endpoints (r) (f : R.E X Q r 0) :
    (R.tables X Q).v r 0 f = 0 ↔ ∀ a (z : (C.d 0).range),
      R.readZero X Q r f (a+z.val) = R.readZero X Q r f a := by
  have e := alt_zero_iff (C:=C) (fun a => f.val ((vertex C).symm a))
  simp only [Equiv.symm_apply_apply] at e
  constructor
  · intro h a z
    have h' : ∀ x : Label C 1, alt (fun i => f.val (x.face i)) = 0 :=
      fun x => congrFun (congrArg Subtype.val h) x
    exact congrArg (asFun X Q r) (e.mp h' a z)
  · intro h
    apply Subtype.ext
    exact funext (e.mpr (fun a z => (asFun X Q r).injective (h a z)))

def chart (Z : AddSubgroup (C.W 0)) (hz : Z = (C.d 0).range)
    (N : ∀ r, Simplex X r → AddSubgroup (C.W 0))
    (hn : ∀ r (σ : Simplex X r) a b, R.sees 0 σ.val a b ↔ a-b ∈ N r σ) :
    Chart (R.tables X Q) Z (Simplex X) Q where
  n := N
  d := incidence X Q
  table := R.readZero X Q
  locality r f σ a b h := by
    apply f.property σ ((vertex C).symm a) ((vertex C).symm b)
    rw [R.same_vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (hn r σ a b).mpr h
  extend r f hf := by
    let g : Label C 0 → Cochain X r Q := fun x => (asFun X Q r).symm (f (vertex C x))
    have hg : g ∈ R.localGroup X Q r 0 := by
      intro σ x y h
      exact hf σ _ _ ((hn r σ _ _).mp ((R.same_vertex σ.val x y).mp h))
    refine ⟨⟨g,hg⟩, ?_⟩
    funext v
    change asFun X Q r ((asFun X Q r).symm (f (vertex C ((vertex C).symm v)))) = f v
    rw [Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  space := R.readZero_space X Q
  endpoints r f := by
    subst Z
    exact R.readZero_endpoints X Q r f

end Braiding.Time.View

#print axioms Braiding.Time.View.chart
