import Braiding.TimeAlt
import Braiding.Exactness
import Braiding.LinkExact
import Formalization.SimplicialCoboundarySquare

/-! Tables on the time nerve, evaluated on actual ordered spatial cochains.
Locality is tested on all inputs, not just the zero orbit of the time group. -/
noncomputable section
namespace Braiding.Time
open GeneralSphereT.SimplicialCochain Descent
variable {V : Type} [LinearOrder V] [Fintype V]
variable {C : Complex} {X : AbstractSimplicialComplex V}

/-- What is seen on each spatial face at a fixed chain degree. -/
structure View (C : Complex) (V : Type) where
  sees : ∀ k, Finset V → C.W k → C.W k → Prop
  mono : ∀ k {I J : Finset V}, I ⊆ J → ∀ {u v}, sees k J u v → sees k I u v

namespace View
variable (R : View C V)

def Same {s : ℕ} (σ : Finset V) (x y : Label C s) :=
  ∀ k e, R.sees k σ (x.atFace k e) (y.atFace k e)

variable {R}
omit [LinearOrder V] [Fintype V] in
theorem Same.mono {s : ℕ} {I J : Finset V} {x y : Label C s}
    (h : R.Same J x y) (sub : I ⊆ J) : R.Same I x y :=
  fun k e => R.mono k sub (h k e)

omit [LinearOrder V] [Fintype V] in
theorem Same.face {s : ℕ} {I : Finset V} {x y : Label C (s+1)}
    (h : R.Same I x y) (i : Fin (s+2)) : R.Same I (x.face i) (y.face i) :=
  fun k e => h k (e.trans (del i))

variable (R X) (Q : Type) [AddCommGroup Q]

def localGroup (r s : ℕ) : AddSubgroup (Label C s → Cochain X r Q) where
  carrier := {f | ∀ (σ : Simplex X r) x y, R.Same σ.val x y → f x σ = f y σ}
  add_mem' := by
    intro a b ha hb σ x y h
    exact congrArg₂ (· + ·) (ha σ x y h) (hb σ x y h)
  neg_mem' := by
    intro a ha σ x y h
    exact congrArg Neg.neg (ha σ x y h)
  zero_mem' := fun _ _ _ _ => rfl

abbrev E (r s : ℕ) := ↥(R.localGroup X Q r s)

def horizontal (r s : ℕ) : R.E X Q r s →+ R.E X Q (r+1) s where
  toFun f := ⟨fun x => coboundary X r (f.val x),by
    intro σ x y h
    simp only [coboundary_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [f.property (eraseVertex X σ v.val v.property) x y (h.mono (Finset.erase_subset _ _))]⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def vertical (r s : ℕ) : R.E X Q r s →+ R.E X Q r (s+1) where
  toFun f := ⟨fun x => alt (fun i => f.val (x.face i)),by
    intro σ x y h
    simp only [alt,Finsupp.finset_sum_apply,Finsupp.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [f.property σ _ _ (h.face i)]⟩
  map_zero' := by ext; simp [alt]
  map_add' := by intros; ext; simp [alt,smul_add,Finset.sum_add_distrib]

def tables : Tables (R.E X Q) where
  h := R.horizontal X Q
  v := R.vertical X Q
  hh r _ f := Subtype.ext (funext (fun x => coboundary_coboundary X r (f.val x)))
  vv _ _ f := Subtype.ext (funext (fun x => faces_zero f.val x))
  square r s f := Subtype.ext (funext (fun (x : Label C (s+1)) => map_alt (coboundary X r).toAddMonoidHom (fun i => f.val (x.face i))))

end View
end Braiding.Time
