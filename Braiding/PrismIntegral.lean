import Formalization.Transport.PrismClosedCommutator

/-!
# The staircase integral over an interval and one spatial simplex

The homogeneous cochain and its pullback adapt the phase-specific
construction of PrismCochains and PrismEvaluation to an arbitrary
abelian group. No finiteness or divisibility is used for coefficients.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory Opposite Simplicial
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain GeneralSphereT.StandardModels
open GeneralSphereT.Transport.Prism (Chains gen boundary boundary_gen faces faces_ofFn
  EM classifyingValue classifyingValue_face affineField layerOf segment spatialVertices)
variable {Y : Type*} {G Q : Type} [AddCommGroup G] [AddCommGroup Q]

def evaluate {T : Type*} (φ : T → Q) : (T →₀ ℤ) →ₗ[ℤ] Q :=
  Finsupp.linearCombination ℤ φ

@[simp] theorem evaluate_single {T : Type*} (φ : T → Q) (x : T) (n : ℤ) :
    evaluate φ (Finsupp.single x n) = n • φ x := by
  simp [evaluate]

/-- Extend a homogeneous cochain by zero in the other degrees. -/
def homogeneous {n : ℕ} (f : (Fin n → Y) → Q) (xs : List Y) : Q :=
  if h : xs.length = n then f (fun i => xs.get (i.cast h.symm)) else 0

@[simp] theorem homogeneous_ofFn {n : ℕ} (f : (Fin n → Y) → Q) (x : Fin n → Y) :
    homogeneous f (List.ofFn x) = f x := by simp [homogeneous]

theorem homogeneous_ofFn_other {n k : ℕ} (f : (Fin n → Y) → Q) (x : Fin k → Y)
    (hne : k ≠ n) : homogeneous f (List.ofFn x) = 0 := by simp [homogeneous,hne]

/-- The usual alternating face equation implies closedness on the entire
augmented list chain group, with no conditions in the other degrees. -/
theorem homogeneous_closed {n : ℕ} (f : (Fin n → Y) → Q)
    (hc : ∀ x : Fin (n+1) → Y, ∑ j : Fin (n+1), ((-1:ℤ)^j.val) • f (fun i => x (j.succAbove i)) = 0) :
    (evaluate (homogeneous f)).comp boundary = 0 := by
  apply Finsupp.lhom_ext'
  intro xs
  apply LinearMap.ext_ring
  change evaluate (homogeneous f) (boundary (gen xs)) = 0
  cases xs with
  | nil => simp [faces]
  | cons y ys =>
    let x : Fin (ys.length+1) → Y := (y::ys).get
    have eq : List.ofFn x = y::ys := List.ofFn_get _
    rw [← eq,boundary_gen,faces_ofFn,map_sum]
    by_cases h : ys.length = n
    · subst n
      simpa [gen] using hc x
    · apply Finset.sum_eq_zero
      intro j _
      simp [gen,homogeneous_ofFn_other f _ h]

/-- The ordinary alternating face cocycle condition on the actual simplices of K. -/
def ClosedOnEM {q p : ℕ} (ω : EM G q p → Q) : Prop :=
  ∀ x : EM G q (p+1), ∑ j : Fin (p+2), ((-1:ℤ)^j.val) • ω ((K (AddCommGrpCat.of G) q).δ j x) = 0

def pullCochain {q p : ℕ} (field : (Fin (q+1) → Y) → G) (ω : EM G (q+1) p → Q) :
    Chains Y →ₗ[ℤ] Q :=
  evaluate (homogeneous fun x : Fin (p+1) → Y => ω (classifyingValue field x))

theorem pullCochain_closed {q p : ℕ} (field : (Fin (q+1) → Y) → G) (ω : EM G (q+1) p → Q)
    (hω : ClosedOnEM ω) : (pullCochain field ω).comp boundary = 0 := by
  apply homogeneous_closed
  intro x
  have e := hω (classifyingValue field x)
  convert e using 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z => ((-1:ℤ)^j.val) • ω z)
    (classifyingValue_face field x (Fin.succAboveOrderEmb j)).symm

variable {V : Type} [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (n p : ℕ)

/-- The signed integral over [a,b] × σ, with the temporal factor first. -/
def integral (ν : EM G (n+1) (p+1) → Q) (a b : Cochain X n G) (σ : Simplex X p) : Q :=
  pullCochain (affineField X n) ν
    (segment (layerOf X n a) (layerOf X n b) (gen (spatialVertices X p σ)))

#print axioms pullCochain_closed

end Braiding.Interval
