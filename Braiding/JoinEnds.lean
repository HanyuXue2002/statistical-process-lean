import Braiding.JoinFaces
import Braiding.JoinTable
import Braiding.JoinField
import Braiding.PrismCoordinates
import Braiding.PrismApex
import Braiding.TimeKClass

/-! The two ends of the join calculation. With no spatial vertices it
reads the common K-field. With one time vertex it reads the apex on the
layer whose primitive is -v. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Braiding.Time.Join
open GeneralSphereT.SimplicialCochain Ladder
open GeneralSphereT.Transport.Prism (classifyingValue affineField spatialVertices)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n r p : ℕ}

def encoding (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G] (n : ℕ) :
    Encoding X G n where
  A := field
  good := field_good
  locality σ _ _ h _ ht _ hv _ := field_local σ h ht hv
  face x k _ ht b := (field_face x k ht b).symm

theorem finish (X : AbstractSimplicialComplex V) (ν : EM G (n+1) (p+1) → Q)
    (hν : EM.differential G Q (n+1) (p+1) ν = 0) :
    ((view X G n).tables X Q).v 0 p ((encoding X G n).component ν 0 p) =
      (common X G n).pull X Q (p+1) ν := by
  apply Subtype.ext
  funext x
  apply Finsupp.ext
  intro σ
  rw [Encoding.finish_apply _ _ hν rfl x σ]
  exact eval_terminal (field x) ν ((joinTop X G n).get x) (field_top x)

theorem field_at_apex (c : V) (v : Cochain X n G) (σ : Simplex X (r+1))
    (e : Emb (n+1) (r+2)) :
    let z := (EM.toK G (n+1) (r+2)).symm (classifyingValue (affineField X n)
      (Fin.cons (0,c) (fun i => (-v,σ.val.orderEmbOfFin σ.property.2 i))))
    let u := List.ofFn (fun i => Interval.tip X r σ (e i))
    z.z e = field ((Free.vertex (model X G n)).symm v)
      (u.filterMap Sum.getLeft?) (u.filterMap Sum.getRight?) := by
  let u := List.ofFn (fun i => Interval.tip X r σ (e i))
  have hb := field_base ((Free.vertex (model X G n)).symm v) (u.filterMap Sum.getRight?)
  dsimp only [Equiv.apply_symm_apply] at hb
  dsimp only
  rcases Interval.apex_coordinate X n r c v σ e with ⟨ha, hz⟩ | ⟨ha, hz⟩
  · rw [ha]
    exact hz.trans hb.1.symm
  · rw [ha]
    exact hz.trans hb.2.symm

theorem at_apex (f : DK.Cycles G Q (n+1) (r+1)) (c : V)
    (v : Cochain X n G) (σ : Simplex X (r+1)) :
    (encoding X G n).value (DK.convertCycle G Q (n+1) (r+1) f).val
      ((Free.vertex (model X G n)).symm v) (spatialVertices X (r+1) σ) =
        Interval.apex X n r f.val c v σ := by
  let w : Fin (r+3) → Cochain X n G × V :=
    Fin.cons (0,c) (fun j => (-v,σ.val.orderEmbOfFin σ.property.2 j))
  let a := classifyingValue (affineField X n) w
  let z := (EM.toK G (n+1) (r+2)).symm a
  let x := (Free.vertex (model X G n)).symm v
  let b : Fin (r+2) → V := fun i => σ.val.orderEmbOfFin σ.property.2 i
  have h := eval_vertex (field x) (DK.convertCycle G Q (n+1) (r+1) f).val b z
    (field_at_apex c v σ)
  rw [Interval.apex_apply]
  exact h.trans (congrArg f.val ((EM.toK G (n+1) (r+2)).apply_symm_apply a))

theorem base (f : DK.Cycles G Q (n+1) (r+1)) (c : V) (v : Cochain X n G) :
    (view X G n).readZero X Q (r+1)
      ((encoding X G n).component (DK.convertCycle G Q (n+1) (r+1) f).val (r+1) 0) v =
        -Interval.apex X n r f.val c v := by
  funext σ
  rw [Encoding.component, pow_one, neg_one_zsmul, map_neg, Pi.neg_apply,
    Pi.neg_apply,Pi.neg_apply]
  exact congrArg Neg.neg (at_apex f c v σ)

end Braiding.Time.Join
