import Braiding.TimeFree
import Braiding.Descent

/-! Eilenberg--Mac Lane space in the simplicial cocycle model.
The temporal differential on functions is the ordinary alternating
differential. The function cochains are unnormalized. -/
noncomputable section
namespace Braiding.Time
open Descent
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {s q : ℕ}

/-- The q-cocycles on the ordered s-simplex. -/
structure EM (G : Type) [AddCommGroup G] (q s : ℕ) where
  z : Emb q s → G
  closed : ∀ e : Emb (q+1) s, alt (fun i => z ((del i).trans e)) = 0

namespace EM
def restrict {t : ℕ} (x : EM G q s) (u : Emb t s) : EM G q t :=
  ⟨fun e => x.z (e.trans u),fun e => x.closed (e.trans u)⟩

def face (i : Fin (s+2)) (x : EM G q (s+1)) : EM G q s := x.restrict (del i)

/-- A cocycle is determined by the values on the faces meeting vertex 0. -/
theorem based_ext {x y : EM G q s} (h : ∀ e : Free.Based q s, x.z e.val = y.z e.val) :
    x = y := by
  have hx (t : EM G q s) (e : Free.Based (q+1) s) :
      t.z (Free.opposite e.val) = alt (fun i => t.z (Free.side e i).val) := by
    have he := t.closed e.val
    rw [alt_succ] at he
    exact sub_eq_zero.mp he
  have eq : x.z = y.z := by
    funext e
    by_cases hz : e 0 = 0
    · exact h ⟨e,hz⟩
    · let l := Free.cone e hz
      exact (congrArg x.z (Free.opposite_cone e hz)).symm.trans
        ((hx x l).trans ((congrArg alt (funext (fun i => h (Free.side l i)))).trans
          ((hx y l).symm.trans (congrArg y.z (Free.opposite_cone e hz)))))
  cases x; cases y; congr

def differential (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (q s : ℕ) :
    (EM G q s → Q) →+ (EM G q (s+1) → Q) where
  toFun f x := alt (fun i => f (x.face i))
  map_zero' := by ext; simp [alt]
  map_add' := by intros; ext; simp [alt,smul_add,Finset.sum_add_distrib]

def base (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (q : ℕ) :
    Base (fun s => EM G q s → Q) where
  d := differential G Q q
  dd s f := funext (fun x =>
    alt_alt_zero (fun e : Emb s (s+2) => f (x.restrict e)) (RelEmbedding.refl _))

/-- Cohomology in degree p+1 on K(G,q). -/
abbrev Cohomology (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (q p : ℕ) :=
  (base G Q q).Cohomology p

end EM

/-- Projection to the augmentation group in degree q. -/
structure Top (C : Complex) (G : Type) [AddCommGroup G] (q : ℕ) where
  iso : C.W q ≃+ G
  vanishes : ∀ x, C.d q x = 0

namespace Top
variable {C : Complex} (T : Top C G q)

def get (x : Label C s) : EM G q s where
  z e := T.iso (x.atFace q e)
  closed e := by
    change alt (fun i => T.iso.toAddMonoidHom (x.atFace q ((del i).trans e))) = 0
    rw [← map_alt,← x.compat,T.vanishes,map_zero]

theorem onto (s : ℕ) : Function.Surjective (T.get (s:=s)) := by
  intro z
  let f : Free.Data C s := fun k => if he : k=q then
    he.symm ▸ (fun e : Free.Based q s => T.iso.symm (z.z e.val)) else 0
  obtain ⟨x,hx,_⟩ := Free.free_specification f
  refine ⟨x,EM.based_ext (fun e => ?_)⟩
  change T.iso (x.atFace q e.val) = z.z e.val
  rw [hx q e]
  simp [f]

@[simp] theorem get_face (x : Label C (s+1)) (i : Fin (s+2)) :
    T.get (x.face i) = (T.get x).face i := rfl
end Top
end Braiding.Time
