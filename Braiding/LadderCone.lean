import Braiding.Ladder
import Braiding.SpaceCone
import Braiding.TimeConeTable

/-!
# Time exactness of the actual augmented cochain ladder

In degree zero of the chain complex we keep the component representative
H(d x). All computations use global cochains. Only the contraction
identities and the independence of unobserved coordinates are tested on
the selected spatial simplex.
-/

noncomputable section
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain
variable {V : Type} [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G]
variable {σ : NonemptySimplex X} (D : SpaceCone X G σ)

/-- Descending through the cochain ladder ends with evaluation at the
chosen apex. All later coordinates have the trivial group. -/
def coneStep : ∀ n k, (model X G n).W k →+ (model X G n).W (k+1)
  | 0, 0 => D.E
  | 0, _+1 => 0
  | n+1, 0 => D.H n
  | n+1, k+1 => coneStep n k

def branch (n : ℕ) : (model X G n).W 0 →+ (model X G n).W 0 :=
  (D.H n).comp (coboundary X n).toAddMonoidHom

def coneData (n : ℕ) : Homotopy (model X G n) where
  h := coneStep X G D n
  P := branch X G D n

theorem coneStep_local : ∀ n k (x y : (model X G n).W k),
    see X G n k σ.val x y →
      see X G n (k+1) σ.val (coneStep X G D n k x) (coneStep X G D n k y)
  | 0, 0, x, y, h => D.E_loc (f:=read X G 0 x) (g:=read X G 0 y) h
  | 0, _+1, _, _, _ => rfl
  | n+1, 0, x, y, h => D.H_loc n (f:=read X G (n+1) x) (g:=read X G (n+1) y) h
  | n+1, k+1, x, y, h => coneStep_local n k x y h

theorem branch_local (n : ℕ) (x y : (model X G n).W 0) (h : see X G n 0 σ.val x y) :
    see X G n 0 σ.val (branch X G D n x) (branch X G D n y) :=
  D.H_loc n (f:=coboundary X n (read X G n x)) (g:=coboundary X n (read X G n y))
    (deriv X G (n+1) 0 σ.val x y h)

theorem branch_boundary (n : ℕ) (x : (model X G n).W 1) :
    branch X G D n ((model X G n).d 0 x) = 0 := by
  change D.H n (coboundary X n ((tail X G n).map x)) = 0
  exact (congrArg (D.H n) ((tail X G n).upper x)).trans (map_zero _)

theorem coneStep_zero : ∀ n (x : (model X G n).W 0),
    see X G n 0 σ.val
      ((model X G n).d 0 (coneStep X G D n 0 x) + branch X G D n x) x
  | 0, x => D.zero (read X G 0 x)
  | n+1, x => D.succ n (read X G (n+1) x)

theorem coneStep_succ : ∀ n k (x : (model X G n).W (k+1)),
    see X G n (k+1) σ.val
      ((model X G n).d (k+1) (coneStep X G D n (k+1) x) +
        coneStep X G D n k ((model X G n).d k x)) x
  | 0, 0, x => by
    change (0 : G) + D.E (constantCochain X x) = x
    exact (zero_add _).trans (D.constant x)
  | 0, k+1, x => by
    change (_ : Unit) = (x : Unit)
    exact Subsingleton.elim _ _
  | n+1, 0, x => coneStep_zero X G D n x
  | n+1, k+1, x => coneStep_succ n k x

/-- Verify every locality and contraction hypothesis on the given simplex. -/
theorem coneData_local (n : ℕ) :
    (coneData X G D n).Local (fun k => (view X G n).sees k σ.val) where
  equiv k := by
    change Equivalence (see X G n k σ.val)
    constructor
    · intro x
      exact (mask_eq X G n k σ.val x x).mpr rfl
    · intro x y h
      exact (mask_eq X G n k σ.val y x).mpr ((mask_eq X G n k σ.val x y).mp h).symm
    · intro x y z h h'
      exact (mask_eq X G n k σ.val x z).mpr
        (((mask_eq X G n k σ.val x y).mp h).trans ((mask_eq X G n k σ.val y z).mp h'))
  add k := by
    intro x y z w h h'
    apply (mask_eq X G n k σ.val _ _).mpr
    rw [map_add, map_add, (mask_eq X G n k σ.val x y).mp h, (mask_eq X G n k σ.val z w).mp h']
  h_loc k := by
    intro x y h
    exact coneStep_local X G D n k x y h
  P_loc := by
    intro x y h
    exact branch_local X G D n x y h
  Pd x := by
    change see X G n 0 σ.val (branch X G D n ((model X G n).d 0 x)) 0
    rw [branch_boundary]
    exact (mask_eq X G n 0 σ.val _ _).mpr rfl
  zero := coneStep_zero X G D n
  succ := coneStep_succ X G D n

/-- The actual local table complex has exact positive time columns for
any coefficient group, without assuming global acyclicity of X. -/
theorem timeExact (n : ℕ) (Q : Type) [AddCommGroup Q] :
    ((view X G n).tables X Q).TimeExact :=
  (view X G n).timeExact X Q fun τ =>
    ⟨_, coneData_local X G (SpaceCone.get X G τ) n⟩

end Braiding.Time.Ladder
