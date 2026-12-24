import Braiding.PrismChange
import Braiding.PrismFlow
import Braiding.TimeKClass
import Braiding.LadderTest

/-! The homomorphism defined by the actual two interval integrals, its
representative formula and a one-simplex comparison with the cone map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain Descent Link Time.Ladder
open Time.DK (Cycles label Normalized)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n r d : ℕ}
variable (hG : ReducedLinks X G d) (hn : n < d)

def cycleFlow (Q : Type) [AddCommGroup Q] (p : ℕ) :
    Cycles G Q (n+1) p →+ (chart Q hG hn).flows p :=
  AddMonoidHom.mk' (fun f : Cycles G Q (n+1) p =>
    flow hG hn p f.val (fun x => congrFun (AddMonoidHom.mem_ker.mp f.property) x)) (by
      intro f g
      apply Subtype.ext
      funext v z
      change readout X n p (f.val + g.val) v z =
        readout X n p f.val v z + readout X n p g.val v z
      unfold readout
      rw [integral_add, integral_add]
      abel)

def cycleClass (Q : Type) [AddCommGroup Q] (r : ℕ) :
    Cycles G Q (n+1) (r+1) →+ Classes Q hG hn r :=
  (QuotientAddGroup.mk' ((chart Q hG hn).decorations r)).comp (cycleFlow hG hn Q (r+1))

theorem class_zero_of_boundary (f : Cycles G Q (n+1) (r+1))
    (hf : label G Q (n+1) (r+1) f = 0) : cycleClass hG hn Q r f = 0 := by
  obtain ⟨b, hb⟩ := (Time.DK.label_zero_iff G Q (n+1) (r+1) f).mp hf
  have key : cycleClass hG hn Q r f = 0 ↔
      cycleFlow hG hn Q (r+1) f ∈ (chart Q hG hn).decorations r :=
    QuotientAddGroup.eq_zero_iff _
  rw [key, decorations]
  let l := fun v => integral X n r b (-v) 0
  refine ⟨fun v => l v - l 0, ?_, sub_self _, ?_⟩
  · intro σ a c h
    exact congrArg (· - l 0 σ) (primitive_local X n r b σ a c h)
  · intro v z
    change readout X n (r+1) f.val v z = Time.View.incidence X Q r
      ((l v - l 0) - (l (v+z.val) - l 0))
    rw [readout_eq, ← hb, sub_sub_sub_cancel_right]
    exact decoration X n r b v z.val z.property

theorem class_congr (f g : Cycles G Q (n+1) (r+1))
    (h : label G Q (n+1) (r+1) f = label G Q (n+1) (r+1) g) :
    cycleClass hG hn Q r f = cycleClass hG hn Q r g := by
  rw [← sub_eq_zero, ← map_sub]
  exact class_zero_of_boundary hG hn (f-g) (by rw [map_sub,h,sub_self])

def cylinder (Q : Type) [AddCommGroup Q] (r : ℕ) :
    Time.EM.Cohomology G Q (n+1) (r+1) →+ Classes Q hG hn r :=
  let rep := Time.DK.normalized_representative G Q (n+1) (r+1)
  AddMonoidHom.mk' (fun u => cycleClass hG hn Q r (rep u).choose) (by
    intro u w
    rw [← map_add]
    apply class_congr
    rw [map_add, (rep u).choose_spec.2, (rep w).choose_spec.2, (rep (u+w)).choose_spec.2])

theorem cylinder_mk (f : Cycles G Q (n+1) (r+1)) :
    cylinder hG hn Q r (label G Q (n+1) (r+1) f) =
      (cycleFlow hG hn Q (r+1) f : Classes Q hG hn r) :=
  class_congr hG hn _ f
    (Time.DK.normalized_representative G Q (n+1) (r+1) (label G Q (n+1) (r+1) f)).choose_spec.2

theorem comparison (hQ : ReducedLinks X Q d) (hp : r+1 < d) (σ : Simplex X (r+1))
    (f : Cycles G Q (n+1) (r+1)) :
    cylinder hG hn Q r (label G Q (n+1) (r+1) f) =
      classification hG hQ hn hp (label G Q (n+1) (r+1) f) ↔
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, readout X n (r+1) f.val v z σ -
        (standardFlow hG hQ hn hp (Time.DK.convertCycle G Q (n+1) (r+1) f)).val v z σ =
          Time.View.incidence X Q r (l v - l (v+z.val)) σ := by
  rw [cylinder_mk]
  exact one_simplex_test hG hQ hn hp σ (Time.DK.convertCycle G Q (n+1) (r+1) f)
    (cycleFlow hG hn Q (r+1) f)

/-- One fixed simplex and normalized input cocycles suffice for the
comparison of homomorphisms. -/
theorem eq_classification_of_local (hQ : ReducedLinks X Q d) (hp : r+1 < d)
    (σ : Simplex X (r+1))
    (check : ∀ f : Cycles G Q (n+1) (r+1), Normalized G Q (n+1) (r+1) f.val →
      ∃ l : Cochain X n G → Simplex X r → Q, Reads (invisible X G n r) l ∧ l 0 = 0 ∧
        ∀ v z, readout X n (r+1) f.val v z σ -
          (standardFlow hG hQ hn hp (Time.DK.convertCycle G Q (n+1) (r+1) f)).val v z σ =
            Time.View.incidence X Q r (l v - l (v+z.val)) σ) :
    cylinder hG hn Q r = (classification hG hQ hn hp).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨f, hf, rfl⟩ := Time.DK.normalized_representative G Q (n+1) (r+1) u
  exact (comparison hG hn hQ hp σ f).mpr (check f hf)

/-- At the trivial-coefficient endpoint the two integral formula gives
the classification unconditionally, even in top spatial degree. -/
theorem trivial_cylinder [Subsingleton Q] :
    cylinder hG hn Q r = (zeroClassification (Q:=Q) hG hn r).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨f, _, rfl⟩ := Time.DK.normalized_representative G Q (n+1) (r+1) u
  rw [cylinder_mk]
  have h : cycleFlow hG hn Q (r+1) f = 0 := Subtype.ext (Subsingleton.elim _ _)
  rw [h]
  rfl

end Braiding.Interval
