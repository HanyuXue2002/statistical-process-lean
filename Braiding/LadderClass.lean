import Braiding.LadderChart
import Braiding.LadderCone
import Braiding.LinkRealization
import Braiding.DescentStandard

/-! Classification of local flows. n = q-1 and r+1 = d-m. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}

def classification (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
    (hn : n < d) (hp : r+1 < d) :
    EM.Cohomology G Q (n+1) (r+1) ≃+ Classes Q hG hn r :=
  (chart Q hG hn).timeFirstClassification (augment G n hQ (by omega)) r
    (space G n hQ hp) (timeExact X G n Q)

def sphereClassification (G Q : Type) [AddCommGroup G] [AddCommGroup Q]
    (h : SphereLinks X d) (hn : n < d) (hp : r+1 < d) :
    EM.Cohomology G Q (n+1) (r+1) ≃+ Classes Q (h.reduced (Q:=G)) hn r :=
  classification h.reduced h.reduced hn hp

/-- In the endpoint case m=0 the coefficient group is trivial. -/
def zeroClassification [Subsingleton Q] (hG : ReducedLinks X G d) (hn : n < d)
    (r : ℕ) : EM.Cohomology G Q (n+1) (r+1) ≃+ Classes Q hG hn r where
  toFun _ := 0
  invFun _ := 0
  left_inv x := by
    induction x using Quotient.inductionOn with | _ a =>
      have ha : a = 0 := Subtype.ext (Subsingleton.elim _ _)
      rw [ha]
      rfl
  right_inv x := by
    induction x using Quotient.inductionOn with | _ a =>
      have ha : a = 0 := Subtype.ext (Subsingleton.elim _ _)
      rw [ha]
      rfl
  map_add' _ _ := (add_zero _).symm

/-- Identification of the class of a prescribed cylinder readout. -/
theorem readout (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
    (hn : n < d) (hp : r+1 < d)
    (ν : (EM.differential G Q (n+1) (r+2)).ker)
    (F : ∀ i j, (view X G n).E X Q i j)
    (finish : ((view X G n).tables X Q).v 0 (r+1) (F 0 (r+1)) =
      (common X G n).pull X Q (r+2) ν.val)
    (mixed : ∀ i j, i+1+j = r+1 →
      ((view X G n).tables X Q).v (i+1) j (F (i+1) j) +
      ((-1:ℤ)^(j+1)) • ((view X G n).tables X Q).h i (j+1) (F i (j+1)) = 0)
    (θ : Cochain X n G → Cochain X (n+1) G → Simplex X (r+1) → Q)
    (base : ∀ v, (view X G n).readZero X Q (r+1) (F (r+1) 0) v =
      θ v (-(coboundary X n v))) :
    ∃ j : (chart Q hG hn).flows (r+1),
      (∀ v z, j.val v z = θ (v+z.val) (-(coboundary X n v)) - θ v (-(coboundary X n v))) ∧
      classification hG hQ hn hp (ν : EM.Cohomology G Q (n+1) (r+1)) =
        (j : Classes Q hG hn r) :=
  (chart Q hG hn).timeFirstClassification_apply
    (augment G n hQ (by omega)) (space G n hQ hp) (timeExact X G n Q)
    ν F finish mixed (coboundary X n).toAddMonoidHom (fun z => z.property) θ base

end Braiding.Time.Ladder
