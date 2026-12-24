import Braiding.LadderRelative
import Braiding.LinkBall

/-! Theorem 5.6, relative assertion for an embedded ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link
variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n r : ℕ}


variable {W : Type} [LinearOrder W] [Fintype W] {Y : AbstractSimplicialComplex W}

/-- One normalized local decoration removes the entire flow, and all its
components on the given embedded ball are zero. -/
theorem ball (h : SphereLinks X d) (e : W ↪o V)
    (hemb : ∀ t ∈ Y, t.map e.toEmbedding ∈ X) (hb : BallLinks Y d)
    (hn : n < d) (hp : r+1 < d)
    (j : (chart Q (h.reduced (Q:=G)) hn).flows (r+1))
    (vanish : ∀ v z (σ : Simplex X (r+1)), σ.val ∈ imageFaces Y e → j.val v z σ = 0) :
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      (∀ v (τ : Simplex X r), τ.val ∈ imageFaces Y e → l v τ = 0) ∧
      ∀ v z, j.val v z + View.incidence X Q r (l v - l (v+z.val)) = 0 :=
  relative h.reduced h.reduced hn hp (image_down Y e) (hb.image_vertex e)
    (marked_of_embedding (marks_image hemb) (vanishing_of_reduced hb.reduced) hp.le)
    j vanish

end Braiding.Time.Ladder
