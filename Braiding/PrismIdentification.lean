import Braiding.JoinEnds
import Braiding.PrismDescent

/-! Theorem 5.6 with the actual interval formula. In this file n+1=q and
r+1=d-m. The G and Q link conditions hold for the sphere in the theorem.
All the Stokes components are constructed on ordered joins. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain Link Time.Ladder
open Time.DK (Cycles label convertCycle)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n r d : ℕ}
variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d) (hn : n < d) (hp : r+1 < d)

/-- Comparison on representatives, without any extra hypotheses on
mixed terms or on the choice of a decoration. -/
theorem cylinder_class (f : Cycles G Q (n+1) (r+1)) :
    cylinder hG hn Q r (label G Q (n+1) (r+1) f) =
      classification hG hQ hn hp (label G Q (n+1) (r+1) f) := by
  obtain ⟨c, _⟩ := distinct_of_reduced hQ (lt_trans (Nat.succ_pos _) hp)
  let B := Time.Join.encoding X G n
  let ν := convertCycle G Q (n+1) (r+1) f
  have hν : Time.EM.differential G Q (n+1) (r+2) ν.val = 0 := ν.property
  exact class_of_components hG hn hQ hp f c (B.component ν.val)
    (Time.Join.finish X ν.val hν)
    (fun i j e => B.mixed ν.val hν (by omega))
    (Time.Join.base f c)

/-- The two interval integrals induce the classification map itself. -/
theorem cylinder_eq_classification :
    cylinder hG hn Q r = (classification hG hQ hn hp).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro u
  obtain ⟨f, _, rfl⟩ := Time.DK.normalized_representative G Q (n+1) (r+1) u
  exact cylinder_class hG hQ hn hp f

/-- The promised normalized representative has exactly the prescribed
class. This equality in fact holds for every cocycle. -/
theorem classification_integral (f : Cycles G Q (n+1) (r+1)) :
    classification hG hQ hn hp (label G Q (n+1) (r+1) f) =
      (cycleFlow hG hn Q (r+1) f : Classes Q hG hn r) :=
  (cylinder_class hG hQ hn hp f).symm.trans (cylinder_mk hG hn f)

/-- The isomorphism on the sphere with the actual cylinder homomorphism
as its forward map. The second case includes the endpoint m = 0. -/
def sphereIntegralIso (G Q : Type) [AddCommGroup G] [AddCommGroup Q]
    (h : SphereLinks X d) (hn : n < d) (hr : r+1 < d ∨ Subsingleton Q) :
    Time.EM.Cohomology G Q (n+1) (r+1) ≃+ Classes Q (h.reduced (Q:=G)) hn r :=
  AddEquiv.ofBijective (cylinder (h.reduced (Q:=G)) hn Q r) (by
    rcases hr with hlt|hz
    · rw [cylinder_eq_classification h.reduced h.reduced hn hlt]
      exact (classification (G:=G) (Q:=Q) h.reduced h.reduced hn hlt).bijective
    · rw [trivial_cylinder]
      exact (zeroClassification (G:=G) (Q:=Q) h.reduced hn r).bijective)

theorem sphereIntegralIso_mk (h : SphereLinks X d) (hn : n < d)
    (hr : r+1 < d ∨ Subsingleton Q) (f : Cycles G Q (n+1) (r+1)) :
    sphereIntegralIso G Q h hn hr (label G Q (n+1) (r+1) f) =
      (cycleFlow h.reduced hn Q (r+1) f : Classes Q (h.reduced (Q:=G)) hn r) :=
  cylinder_mk h.reduced hn f

/-- Read the representative on an individual simplex before quotienting. -/
theorem cycleFlow_apply (f : Cycles G Q (n+1) (r+1))
    (v : Cochain X n G) (z : closed X G n) (σ : Simplex X (r+1)) :
    (cycleFlow hG hn Q (r+1) f).val v z σ =
      integral X n (r+1) f.val (-v) z.val σ - integral X n (r+1) f.val (-v) 0 σ := rfl

/-- A single normalized decoration compares the two global representatives.
In particular the comparison holds on every face simultaneously. -/
theorem integral_decoration (f : Cycles G Q (n+1) (r+1)) :
    ∃ l : Cochain X n G → Simplex X r → Q,
      Descent.Reads (invisible X G n r) l ∧ l 0 = 0 ∧
        ∀ v z, readout X n (r+1) f.val v z -
          (standardFlow hG hQ hn hp (convertCycle G Q (n+1) (r+1) f)).val v z =
            Time.View.incidence X Q r (l v - l (v+z.val)) := by
  let a := cycleFlow hG hn Q (r+1) f
  let b := standardFlow hG hQ hn hp (convertCycle G Q (n+1) (r+1) f)
  have he : (a : Classes Q hG hn r) = b :=
    (classification_integral hG hQ hn hp f).symm.trans
      (classification_mk hG hQ hn hp (convertCycle G Q (n+1) (r+1) f))
  apply (decorations hG hn r (a-b)).mp
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change (QuotientAddGroup.mk' _) (a-b) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr he

end Braiding.Interval
