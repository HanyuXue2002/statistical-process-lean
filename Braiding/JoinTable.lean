import Braiding.JoinEval
import Braiding.LadderCaps
import Braiding.PrismInterval

/-! Pull a cocycle on K back along the join of a time face and a spatial
face. The join boundary has two summands. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Time.Join
open GeneralSphereT.SimplicialCochain Ladder
open GeneralSphereT.Transport.Prism (spatialVertices gen boundary_gen faces_ofFn)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {n p i j : ℕ}

abbrev times (s : ℕ) : List (Fin (s+1)) := List.ofFn id

structure Encoding (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G] (n : ℕ) where
  A : ∀ {s}, Label (model X G n) s → List (Fin (s+1)) → List V → G
  good : ∀ {s r} (x : Label (model X G n) s) (σ : Simplex X r),
    Good (n+1) (A x) (times s) (spatialVertices X r σ)
  locality : ∀ {s r} (σ : Simplex X r) (x y : Label (model X G n) s),
    (view X G n).Same σ.val x y → ∀ a : List (Fin (s+1)), a.Sublist (times s) →
      ∀ b : List V, b.Sublist (spatialVertices X r σ) → a.length+b.length=n+2 → A x a b = A y a b
  face : ∀ {s} (x : Label (model X G n) (s+1)) (k : Fin (s+2))
    (a : List (Fin (s+1))), a.Sublist (times s) → ∀ b, A (x.face k) a b = A x (a.map (del k)) b

namespace Encoding
variable (B : Encoding X G n) (ν : EM G (n+1) p → Q)

def value {s} (x : Label (model X G n) s) (v : List V) : Q :=
  eval (B.A x) ν (times s) v

theorem value_local (σ : Simplex X i) (x y : Label (model X G n) j)
    (h : (view X G n).Same σ.val x y) :
    B.value ν x (spatialVertices X i σ) = B.value ν y (spatialVertices X i σ) := by
  have e := eval_congr (B.A x) (B.A y) ν id (times j) (spatialVertices X i σ)
    (fun a ha b hb l => by rw [List.map_id]; exact B.locality σ x y h a ha b hb l)
  rw [List.map_id] at e
  exact e

def raw (i j : ℕ) : (view X G n).E X Q i j :=
  ⟨fun x => Finsupp.equivFunOnFinite.symm (fun σ => B.value ν x (spatialVertices X i σ)),
   fun σ x y h => B.value_local ν σ x y h⟩

theorem time_D (x : Label (model X G n) (j+1)) (v : List V) :
    D (fun a => eval (B.A x) ν a v) (times (j+1)) =
      alt (fun k => B.value ν (x.face k) v) := by
  rw [times, D_ofFn]
  apply congrArg alt
  funext k
  have e := eval_congr (B.A (x.face k)) (B.A x) ν (del k) (times j) v
    (fun a ha b _ _ => B.face x k a ha b)
  rw [times,List.map_ofFn] at e
  exact e.symm

theorem vertical (x : Label (model X G n) (j+1)) (σ : Simplex X i) :
    (((view X G n).tables X Q).v i j (B.raw ν i j)).val x σ =
      D (fun a => eval (B.A x) ν a (spatialVertices X i σ)) (times (j+1)) := by
  rw [B.time_D]
  change alt (fun k => (B.raw ν i j).val (x.face k)) σ = _
  simp only [alt,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  rfl

theorem spatial_D (f : List V → Q) (σ : Simplex X (i+1)) :
    View.incidence X Q i (fun τ => f (spatialVertices X i τ)) σ =
      D f (spatialVertices X (i+1) σ) := by
  have e := Interval.incidence_boundary X i (Interval.evaluate f) σ
  simp only [spatialVertices] at e ⊢
  rw [boundary_gen, faces_ofFn, map_sum] at e
  rw [D_ofFn]
  simp only [map_smul,gen,Interval.evaluate_single,one_zsmul] at e
  exact e

theorem horizontal (x : Label (model X G n) j) (σ : Simplex X (i+1)) :
    (((view X G n).tables X Q).h i j (B.raw ν i j)).val x σ =
      D (B.value ν x) (spatialVertices X (i+1) σ) :=
  spatial_D (B.value ν x) σ

theorem joint (hν : EM.differential G Q (n+1) p ν = 0) (deg : i+j+2=p) :
    ((view X G n).tables X Q).v (i+1) j (B.raw ν (i+1) j) +
      (-1:ℤ)^(j+2) • ((view X G n).tables X Q).h i (j+1) (B.raw ν i (j+1)) = 0 := by
  apply Subtype.ext
  funext x
  apply Finsupp.ext
  intro σ
  have e := eval_closed (B.A x) ν hν (times (j+1)) (spatialVertices X (i+1) σ)
    (B.good x σ) (by simp only [times, spatialVertices, List.length_ofFn]; omega)
  rw [show (times (j+1)).length = j+2 from List.length_ofFn] at e
  change (((view X G n).tables X Q).v (i+1) j (B.raw ν (i+1) j)).val x σ +
    (-1:ℤ)^(j+2) • (((view X G n).tables X Q).h i (j+1) (B.raw ν i (j+1))).val x σ = 0
  rw [B.vertical,B.horizontal]
  exact e

def component (i j : ℕ) : (view X G n).E X Q i j :=
  (-1:ℤ)^(j+1) • B.raw ν i j

theorem mixed (hν : EM.differential G Q (n+1) p ν = 0) (deg : i+j+2=p) :
    ((view X G n).tables X Q).v (i+1) j (B.component ν (i+1) j) +
      (-1:ℤ)^(j+1) • ((view X G n).tables X Q).h i (j+1) (B.component ν i (j+1)) = 0 := by
  unfold component
  rw [map_zsmul, map_zsmul, ← smul_add, B.joint ν hν deg, smul_zero]

theorem finish_apply (hν : EM.differential G Q (n+1) p ν = 0) (deg : j+1=p)
    (x : Label (model X G n) (j+1)) (σ : Simplex X 0) :
    (((view X G n).tables X Q).v 0 j (B.component ν 0 j)).val x σ = B.value ν x [] := by
  have e := eval_closed (B.A x) ν hν (times (j+1)) (spatialVertices X 0 σ)
    (B.good x σ) (by simp only [times, spatialVertices, List.length_ofFn]; omega)
  rw [show (times (j+1)).length = j+2 from List.length_ofFn, ← B.vertical ν x σ] at e
  rw [spatialVertices, List.ofFn_succ, List.ofFn_zero, D, D, sub_zero, pow_succ, mul_neg_one,
    neg_zsmul, ← sub_eq_add_neg, sub_eq_zero] at e
  rw [component,map_zsmul]
  change (-1:ℤ)^(j+1) • (((view X G n).tables X Q).v 0 j (B.raw ν 0 j)).val x σ = _
  rw [e, ← mul_zsmul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul]
  rfl

end Encoding
end Braiding.Time.Join
