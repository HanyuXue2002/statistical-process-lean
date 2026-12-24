import Braiding.LadderCone
import Braiding.DescentStandard

/-!
# An additive standard solution by iterated time cones

The primitive of a time table is evaluated on the actual global cone
at each spatial simplex. The recursion alternates this explicit primitive
and the spatial coboundary. The Stokes equations are proved, rather than
supplied as input.
-/

noncomputable section
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Braiding.Descent
variable {V : Type} [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G] (n : ℕ)
variable (Q : Type) [AddCommGroup Q]


/-- Each output coordinate uses the least vertex of its own simplex. -/
def faceCone {r s : ℕ} (σ : Simplex X r) (x : Label (model X G n) s) :
    Label (model X G n) (s+1) :=
  (coneData X G (SpaceCone.get X G ⟨σ.val,σ.property.1⟩) n).cone x

def timePrimitive (r s : ℕ) : (view X G n).E X Q r (s+1) →+ (view X G n).E X Q r s where
  toFun f := ⟨fun x => Finsupp.equivFunOnFinite.symm (fun σ => f.val (faceCone X G n σ x) σ), by
    intro σ x y h
    exact f.property σ _ _ ((coneData_local X G
      (SpaceCone.get X G ⟨σ.val,σ.property.1⟩) n).cone_local h)⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    apply Finsupp.ext
    intro σ
    rfl
  map_add' f g := by
    apply Subtype.ext
    funext x
    apply Finsupp.ext
    intro σ
    rfl

@[simp] theorem timePrimitive_apply (r s : ℕ) (f : (view X G n).E X Q r (s+1))
    (x : Label (model X G n) s) (σ : Simplex X r) :
    (timePrimitive X G n Q r s f).val x σ = f.val (faceCone X G n σ x) σ := rfl

/-- The time coboundary has this additive right inverse on closed tables. -/
theorem timePrimitive_spec (r s : ℕ) (f : (view X G n).E X Q r (s+1)) (hf : ((view X G n).tables X Q).v r (s+1) f = 0) :
    ((view X G n).tables X Q).v r s (timePrimitive X G n Q r s f) = f := by
  apply Subtype.ext
  funext x
  apply Finsupp.ext
  intro σ
  let H := SpaceCone.get X G (⟨σ.val,σ.property.1⟩ : NonemptySimplex X)
  have closed (y : Label (model X G n) (s+2)) :
      alt (fun i => f.val (y.face i) σ) = 0 := by
    have hy := congrArg (fun a : (view X G n).E X Q r (s+2) => a.val y σ) hf
    change alt (fun i => f.val (y.face i)) σ = 0 at hy
    simpa only [alt, Finsupp.finsetSum_apply, Finsupp.smul_apply] using hy
  have hx := (coneData_local X G H n).primitive (fun y => f.val y σ) (f.property σ) closed x
  change alt (fun i => (timePrimitive X G n Q r s f).val (x.face i)) σ = f.val x σ
  simpa only [alt, Finsupp.finsetSum_apply, Finsupp.smul_apply, timePrimitive_apply, faceCone, H]
    using hx

/-- Fix the input degree p+1 during recursion. This avoids transporting
the input at every step and keeps the spatial recursion literal. -/
def component (p : ℕ) : ∀ r s, r+s = p → (view X G n).E X Q 0 (p+1) →+ (view X G n).E X Q r s
  | 0, s, h => by
    have hs : s = p := (Nat.zero_add s).symm.trans h
    subst s
    exact timePrimitive X G n Q 0 p
  | r+1, s, h =>
    (timePrimitive X G n Q (r+1) s).comp
      ((((view X G n).tables X Q).h r (s+1)).comp (component p r (s+1) (by omega)))

theorem component_zero (p : ℕ) (h : 0+p = p) :
    component X G n Q p 0 p h = timePrimitive X G n Q 0 p := rfl

theorem component_succ (p r s : ℕ) (h : r+1+s = p) (a : (view X G n).E X Q 0 (p+1)) :
    component X G n Q p (r+1) s h a = timePrimitive X G n Q (r+1) s
      (((view X G n).tables X Q).h r (s+1) (component X G n Q p r (s+1) (by omega) a)) := rfl

theorem component_stokes (p r s : ℕ) (h : r+s = p) (a : (view X G n).E X Q 0 (p+1))
    (hh : ((view X G n).tables X Q).h 0 (p+1) a = 0) (hv : ((view X G n).tables X Q).v 0 (p+1) a = 0) :
    ((view X G n).tables X Q).Stokes a (component X G n Q p r s h a) := by
  induction r generalizing s with
  | zero =>
    have hs : s = p := (Nat.zero_add s).symm.trans h
    subst s
    exact .finish (timePrimitive_spec X G n Q 0 p a hv)
  | succ r ih =>
    have hs : r+(s+1) = p := by omega
    have chain := ih (s+1) hs
    rw [component_succ]
    refine .step ?_ chain
    apply timePrimitive_spec
    rw [← ((view X G n).tables X Q).square]
    exact chain.closed hh

/-- The standard component in any bidegree. -/
def F (r s : ℕ) : (view X G n).E X Q 0 (r+s+1) →+ (view X G n).E X Q r s :=
  component X G n Q (r+s) r s rfl

theorem F_stokes (r s : ℕ) (a : (view X G n).E X Q 0 (r+s+1))
    (hh : ((view X G n).tables X Q).h 0 (r+s+1) a = 0) (hv : ((view X G n).tables X Q).v 0 (r+s+1) a = 0) :
    ((view X G n).tables X Q).Stokes a (F X G n Q r s a) :=
  component_stokes X G n Q (r+s) r s rfl a hh hv

/-- The last component is automatically a conserved transport potential. -/
def potential (p : ℕ) : ((view X G n).tables X Q).cycles 0 (p+1) →+ Chart.Pot ((view X G n).tables X Q) p :=
  ((F X G n Q p 0).comp (((view X G n).tables X Q).cycles 0 (p+1)).subtype).codRestrict _ (fun a =>
    (F_stokes X G n Q p 0 a.val a.property.1 a.property.2).closed a.property.1)

@[simp] theorem potential_val (p : ℕ) (a : ((view X G n).tables X Q).cycles 0 (p+1)) :
    (potential X G n Q p a).val = F X G n Q p 0 a.val := rfl

end Braiding.Time.Ladder
