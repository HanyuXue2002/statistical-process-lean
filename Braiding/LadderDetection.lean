import Braiding.LadderSimplex
import Braiding.LadderBall

/-! The two local detection statements of Theorem 5.6.
The second case of the degree hypothesis includes m = 0 with Q₀ = 0. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V W G Q : Type} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
variable [AddCommGroup G] [AddCommGroup Q] {X : AbstractSimplicialComplex V}
variable {Y : AbstractSimplicialComplex W} {d n r : ℕ}
variable (h : SphereLinks X d) (hn : n < d) (hp : r+1 < d ∨ Subsingleton Q)
include hp

theorem local_detection (σ : Simplex X (r+1))
    (j : (chart Q (h.reduced (Q:=G)) hn).flows (r+1))
    (vanish : ∀ v z, j.val v z σ = 0) :
    (j : Classes Q (h.reduced (Q:=G)) hn r) = 0 := by
  rcases hp with hp | hq
  · exact class_zero_of_simplex h.reduced h.reduced hn hp σ j vanish
  · have zero : j = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [zero]
    rfl

theorem relative_detection (e : W ↪o V)
    (hemb : ∀ t ∈ Y, t.map e.toEmbedding ∈ X) (hb : BallLinks Y d)
    (j : (chart Q (h.reduced (Q:=G)) hn).flows (r+1))
    (vanish : ∀ v z (σ : Simplex X (r+1)), σ.val ∈ imageFaces Y e → j.val v z σ = 0) :
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      (∀ v (τ : Simplex X r), τ.val ∈ imageFaces Y e → l v τ = 0) ∧
      ∀ v z, j.val v z + View.incidence X Q r (l v - l (v+z.val)) = 0 := by
  rcases hp with hp | hq
  · exact ball h e hemb hb hn hp j vanish
  · exact ⟨0, fun _ _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ => Subsingleton.elim _ _⟩

end Braiding.Time.Ladder
