import Braiding.LadderChart
import Braiding.LadderCone
import Braiding.TimeMarkedSimplex

/-!
# Simplex detection for the actual augmented spatial ladder

Use only the reduced link hypotheses for the two coefficient groups.
At the detected simplex, the correction vanishes on every codimension-one
face. No extension assumption on independently specified local labels is
required.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link

variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}

variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d) (hn : n < d)
    (hp : r+1 < d) (σ : Simplex X (r+1))

include hQ hp

theorem simplex_detect (j : (chart Q hG hn).flows (r+1))
    (zeroOn : ∀ v z, j.val v z σ = 0) :
    ∃ l : Cochain X n G → Simplex X r → Q, Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      (∀ v (τ : Simplex X r), τ.val ⊆ σ.val → l v τ = 0) ∧
      ∀ v z, j.val v z + View.incidence X Q r (l v - l (v+z.val)) = 0 := by
  obtain ⟨loc,law,cons⟩ := (solutions hG hn _ j.val).mp j.property
  exact View.simplex_detect (R:=view X G n) (caps X G n).cut
    (constants_of_links (vanishing_of_reduced hQ) (by omega))
    (supported_exact_of_links d (vanishing_of_reduced hQ) hp) (timeExact X G n Q)
    (closed X G n) (endpoints hG hn) (invisible X G n) (invisible_iff X G n)
    σ j.val loc law cons zeroOn

theorem class_zero_of_simplex (j : (chart Q hG hn).flows (r+1))
    (zeroOn : ∀ v z, j.val v z σ = 0) : (j : Classes Q hG hn r) = 0 :=
  View.class_zero_of_simplex (R:=view X G n) (caps X G n).cut
    (constants_of_links (vanishing_of_reduced hQ) (by omega))
    (supported_exact_of_links d (vanishing_of_reduced hQ) hp) (timeExact X G n Q)
    (closed X G n) (endpoints hG hn) (invisible X G n) (invisible_iff X G n)
    σ j zeroOn

theorem class_eq_of_simplex (j k : (chart Q hG hn).flows (r+1))
    (agree : ∀ v z, j.val v z σ = k.val v z σ) : (j : Classes Q hG hn r) = k :=
  View.class_eq_of_simplex (R:=view X G n) (caps X G n).cut
    (constants_of_links (vanishing_of_reduced hQ) (by omega))
    (supported_exact_of_links d (vanishing_of_reduced hQ) hp) (timeExact X G n Q)
    (closed X G n) (endpoints hG hn) (invisible X G n) (invisible_iff X G n)
    σ j k agree

end Braiding.Time.Ladder

#print axioms Braiding.Time.Ladder.simplex_detect
#print axioms Braiding.Time.Ladder.class_zero_of_simplex
#print axioms Braiding.Time.Ladder.class_eq_of_simplex
