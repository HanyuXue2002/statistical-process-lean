import Braiding.PrismMap
import Braiding.PrismApex

/-! Passing from the single-apex representative to the two interval
integrals changes the local flow by one normalized decoration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain Descent Link Time.Ladder
open Time.DK (Cycles label convertCycle)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n r d : ℕ}
variable (hG : ReducedLinks X G d) (hn : n < d)

theorem class_of_apex (f : Cycles G Q (n+1) (r+1)) (c : V)
    (j : (chart Q hG hn).flows (r+1))
    (hj : ∀ v z, j.val v z = -apex X n r f.val c (v+z.val) - -apex X n r f.val c v) :
    cylinder hG hn Q r (label G Q (n+1) (r+1) f) = (j : Classes Q hG hn r) := by
  let k := cycleFlow hG hn Q (r+1) f
  let mk := QuotientAddGroup.mk' ((chart Q hG hn).decorations r)
  rw [cylinder_mk]
  change mk k = mk j
  rw [← sub_eq_zero, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply (decorations hG hn r (k-j)).mpr
  obtain ⟨l, hl, hz, he⟩ := apex_comparison X n r f.val
    (fun x => congrFun (AddMonoidHom.mem_ker.mp f.property) x) c
  refine ⟨l,hl,hz,fun v z => ?_⟩
  change readout X n (r+1) f.val v z - j.val v z = _
  rw [hj, ← he]
  abel

theorem class_of_components (hQ : ReducedLinks X Q d) (hp : r+1 < d)
    (f : Cycles G Q (n+1) (r+1)) (c : V)
    (F : ∀ i j, (view X G n).E X Q i j)
    (finish : ((view X G n).tables X Q).v 0 (r+1) (F 0 (r+1)) =
      (common X G n).pull X Q (r+2) (convertCycle G Q (n+1) (r+1) f).val)
    (mixed : ∀ i j, i+1+j = r+1 →
      ((view X G n).tables X Q).v (i+1) j (F (i+1) j) +
      ((-1:ℤ)^(j+1)) • ((view X G n).tables X Q).h i (j+1) (F i (j+1)) = 0)
    (base : ∀ v, (view X G n).readZero X Q (r+1) (F (r+1) 0) v =
      -apex X n r f.val c v) :
    cylinder hG hn Q r (label G Q (n+1) (r+1) f) =
      classification hG hQ hn hp (label G Q (n+1) (r+1) f) := by
  obtain ⟨j,hj,he⟩ := Time.Ladder.readout hG hQ hn hp
    (convertCycle G Q (n+1) (r+1) f) F finish mixed (fun v _ => -apex X n r f.val c v) base
  exact (class_of_apex hG hn f c j hj).trans he.symm

end Braiding.Interval
