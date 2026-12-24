import Braiding.PrismWalk
import Braiding.PrismInterval
import Braiding.LadderChart

/-! The two interval integrals from the appendix define a local conserved
flow. The common initial primitive is -v and the final ones are z and 0. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain Descent Link Time.Ladder
open GeneralSphereT.Transport.Prism (EM)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n p d : ℕ}

theorem primitive_local (X : AbstractSimplicialComplex V) (n p : ℕ)
    (ν : EM G (n+1) (p+1) → Q) :
    Reads (invisible X G n p) (fun v => integral X n p ν (-v) 0) := by
  intro σ a b h
  have eq := (invisible_on_faces X G n p σ a b).mp h
  exact integral_local X n p ν σ (-a) 0 (-b) 0
    (fun τ hτ => by rw [Finsupp.neg_apply, Finsupp.neg_apply, eq τ hτ]) (fun _ _ => rfl)

def readout (X : AbstractSimplicialComplex V) (n p : ℕ) (ν : EM G (n+1) (p+1) → Q)
    (v : Cochain X n G) (z : closed X G n) : Simplex X p → Q :=
  integral X n p ν (-v) z.val - integral X n p ν (-v) 0

theorem readout_eq (ν : EM G (n+1) (p+1) → Q) (v : Cochain X n G) (z : closed X G n) :
    readout X n p ν v z = integral X n p ν (-(v+z.val)) 0 - integral X n p ν (-v) 0 := by
  have eq := integral_shift X n p ν (-(v+z.val)) 0 z.val z.property
  rw [show -(v+z.val)+z.val = -v by abel, zero_add] at eq
  exact congrArg (· - integral X n p ν (-v) 0) eq

/-- The cylinder formula satisfies all three defining equations.
No sphere or link hypotheses are needed here. -/
theorem laws (X : AbstractSimplicialComplex V) (n p : ℕ)
    (ν : EM G (n+1) (p+1) → Q) (hν : ClosedOnEM ν) :
    Local (closed X G n) (invisible X G n p) (readout X n p ν) ∧
    Law (closed X G n) (readout X n p ν) ∧
    ∀ v z, Time.View.incidence X Q p (readout X n p ν v z) = 0 := by
  have h := (local_law_iff (closed X G n) (invisible X G n p) (readout X n p ν)).mpr
    ⟨_, primitive_local X n p ν, readout_eq ν⟩
  refine ⟨h.1, h.2, fun v z => ?_⟩
  rw [readout_eq]
  exact conserved X n p ν hν v z.val z.property

def flow (hG : ReducedLinks X G d) (hn : n < d) (p : ℕ)
    (ν : EM G (n+1) (p+1) → Q) (hν : ClosedOnEM ν) :
    (chart Q hG hn).flows p :=
  ⟨readout X n p ν, (solutions hG hn p _).mpr (laws X n p ν hν)⟩

end Braiding.Interval
