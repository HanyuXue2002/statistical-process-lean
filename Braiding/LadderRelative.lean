import Braiding.LadderChart
import Braiding.LadderCone
import Braiding.LinkRealization
import Braiding.TimeMarked
import Braiding.LinkMarked

/-! Classification of local flows. n = q-1 and r+1 = d-m. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}

variable {D : Set (Finset V)}

theorem relative (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
    (hn : n < d) (hp : r+1 < d)
    (down : View.Down D) (hne : ∃ a : V, ({a} : Finset V) ∈ D)
    (marked : MarkedVanishing X Q D (r+1))
    (j : (chart Q hG hn).flows (r+1))
    (vanish : ∀ v z (σ : Simplex X (r+1)), σ.val ∈ D → j.val v z σ = 0) :
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      (∀ v (τ : Simplex X r), τ.val ∈ D → l v τ = 0) ∧
      ∀ v z, j.val v z + View.incidence X Q r (l v - l (v+z.val)) = 0 := by
  obtain ⟨loc,law,cons⟩ := (solutions hG hn _ j.val).mp j.property
  exact View.marked_detect (R:=view X G n) down hne (caps X G n).cut
    (constants_of_links (vanishing_of_reduced hQ) (by omega))
    (relative_exact (supported_exact_of_links d (vanishing_of_reduced hQ) hp) marked)
    (timeExact X G n Q) (closed X G n) (endpoints hG hn)
    (invisible X G n) (invisible_iff X G n) j.val loc law cons vanish

end Braiding.Time.Ladder
