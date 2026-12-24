import Braiding.TimeAlt
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-! Normalization of arbitrary function-valued cochains on a simplicial
abelian group, by successively killing degeneracies from the left. -/
noncomputable section
open CategoryTheory Opposite Simplicial
namespace Braiding.Time.DK

variable (A : SimplicialObject AddCommGrpCat.{0}) (Q : Type) [AddCommGroup Q]

def diff (s : ℕ) : (A.obj (op ⦋s⦌) → Q) →+ (A.obj (op ⦋s+1⦌) → Q) where
  toFun f x := alt (fun i => f (A.δ i x))
  map_zero' := by ext; simp [alt]
  map_add' := by intros; ext; simp [alt,smul_add,Finset.sum_add_distrib]

variable {A Q} {p : ℕ}

theorem diff_sq (f : A.obj (op ⦋p⦌) → Q) :
    diff A Q (p+1) (diff A Q p f) = 0 := by
  funext x
  change alt (fun i => alt (fun j => f (A.δ j (A.δ i x)))) = 0
  apply alt_sq
  intro i j
  apply congrArg f
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply]
  rcases lt_or_ge j.castSucc i with a|a
  · rw [Fin.succAbove_of_castSucc_lt _ _ a,Fin.predAbove_of_castSucc_lt _ _ a,
      A.δ_comp_δ' a]
  · rw [Fin.succAbove_of_le_castSucc _ _ a,Fin.predAbove_of_le_castSucc _ _ a,
      ← A.δ_comp_δ'' a]
    rfl

private theorem paired {n : ℕ} (i : Fin (n+1)) (g : Fin (n+2) → Q)
    (early : ∀ j : Fin (n+1), j < i → g j.castSucc = 0)
    (middle : g i.castSucc = g i.succ) :
    alt g = ∑ j : Fin (n+1), if i < j then -((-1 : ℤ)^j.val • g j.succ) else 0 := by
  unfold alt
  rw [Fin.sum_univ_succAbove _ i.castSucc, Fin.val_castSucc]
  let h (j : Fin (n+1)) := if i < j then -((-1 : ℤ)^j.val • g j.succ) else 0
  let v := (-1 : ℤ)^i.val • g i.castSucc
  have e : ∀ j : Fin (n+1),
      (-1 : ℤ)^(i.castSucc.succAbove j).val • g (i.castSucc.succAbove j) =
        h j + (if j = i then -v else 0) := by
    intro j
    rcases lt_trichotomy j i with a|a|a
    · rw [Fin.succAbove_of_castSucc_lt _ _ (show j.castSucc < i.castSucc from a), early j a]
      simp [h,a.ne,not_lt_of_ge a.le]
    · subst j
      rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
      simp [h,v,middle,pow_succ]
    · rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ j.castSucc from a.le)]
      simp [h,a,a.ne',pow_succ]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change v + (_ + -v) = _
  rw [add_comm _ (-v),← add_assoc,add_neg_cancel,zero_add]

private theorem before (i : Fin (p+1)) (j : Fin (p+2)) (h : j < i.castSucc)
    (x : A.obj (op ⦋p+1⦌)) (f : A.obj (op ⦋p+1⦌) → Q)
    (prev : ∀ k : Fin (p+1), k < i → ∀ y, f (A.σ k y) = 0) :
    f (A.δ j.castSucc (A.σ i.castSucc x)) = 0 := by
  change j.val < i.val at h
  let k : Fin (p+1) := ⟨i.val-1,by omega⟩
  have e : i.castSucc = k.succ := by ext; simp [k]; omega
  rw [e, ← AddCommGrpCat.comp_apply,A.δ_comp_σ_of_le (show j ≤ k.castSucc by change j.val ≤ i.val - 1; omega),
    AddCommGrpCat.comp_apply]
  exact prev k (by change i.val - 1 < i.val; omega) _

private theorem tail_zero (i : Fin (p+1)) (x : A.obj (op ⦋p+1⦌))
    (f : A.obj (op ⦋p+1⦌) → Q) (hf : diff A Q (p+1) f = 0)
    (prev : ∀ k : Fin (p+1), k < i → ∀ y, f (A.σ k y) = 0) :
    (∑ j : Fin (p+2), if i.castSucc < j then (-1 : ℤ)^j.val • f (A.σ i (A.δ j x))
      else 0) = 0 := by
  let g (j : Fin (p+3)) := f (A.δ j (A.σ i.castSucc x))
  have h : alt g = 0 := congrFun hf _
  have m : g i.castSucc.castSucc = g i.castSucc.succ := by
    simp only [g,← AddCommGrpCat.comp_apply,A.δ_comp_σ_self,A.δ_comp_σ_succ]
  rw [paired i.castSucc g (fun j hj => before i j hj x f prev) m] at h
  apply neg_eq_zero.mp
  rw [← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  by_cases hj : i.castSucc < j
  · rw [ite_eq_left hj,ite_eq_left hj]
    simp only [g,← AddCommGrpCat.comp_apply,A.δ_comp_σ_of_gt hj]
  · rw [ite_eq_right hj,ite_eq_right hj,neg_zero]

private theorem one_more {n : ℕ} (f : A.obj (op ⦋n+2⦌) → Q) (l : Fin (n+1))
    (prev : ∀ k : Fin (n+2), k < l.succ → ∀ y, f (A.σ k y) = 0)
    (t : Fin (n+1)) (ht : t ≤ l) (x : A.obj (op ⦋n⦌)) :
    f (A.σ l.succ (A.σ t x)) = 0 := by
  rw [← AddCommGrpCat.comp_apply,← A.σ_comp_σ ht,AddCommGrpCat.comp_apply]
  exact prev t.castSucc (by change t.val < l.val + 1; omega) _

private theorem diagonal_early (i : Fin (p+1)) (x : A.obj (op ⦋p⦌))
    (f : A.obj (op ⦋p+1⦌) → Q)
    (prev : ∀ k : Fin (p+1), k < i → ∀ y, f (A.σ k y) = 0)
    (j : Fin (p+2)) (hj : j < i.castSucc) :
    f (A.σ i (A.δ j (A.σ i x))) = 0 := by
  change j.val < i.val at hj
  cases p with
  | zero => omega
  | succ n =>
    let l : Fin (n+1) := ⟨i.val-1,by omega⟩
    let k : Fin (n+2) := ⟨j.val,by omega⟩
    have el : i = l.succ := by ext; simp [l]; omega
    have ek : j = k.castSucc := by ext; rfl
    rw [el] at prev ⊢
    rw [ek,← AddCommGrpCat.comp_apply (A.σ l.succ) (A.δ k.castSucc),
      A.δ_comp_σ_of_le (show k ≤ l.castSucc by change j.val ≤ i.val - 1; omega),AddCommGrpCat.comp_apply]
    exact one_more f l prev l le_rfl _

private theorem diagonal (i : Fin (p+1)) (x : A.obj (op ⦋p⦌))
    (f : A.obj (op ⦋p+1⦌) → Q) (hf : diff A Q (p+1) f = 0)
    (prev : ∀ k : Fin (p+1), k < i → ∀ y, f (A.σ k y) = 0) :
    diff A Q p (fun y => f (A.σ i y)) (A.σ i x) =
      (-1 : ℤ)^i.val • f (A.σ i x) := by
  let g (j : Fin (p+2)) := f (A.σ i (A.δ j (A.σ i x)))
  let v := (-1 : ℤ)^i.val • f (A.σ i x)
  change (∑ j : Fin (p+2), (-1 : ℤ)^j.val • g j) = v
  have e (j : Fin (p+2)) : (-1 : ℤ)^j.val • g j =
      (if i.castSucc < j then (-1 : ℤ)^j.val • g j else 0) +
      (if j = i.castSucc then v else 0) := by
    rcases lt_trichotomy j i.castSucc with a|a|a
    · have h : g j = 0 := diagonal_early i x f prev j a
      simp [h,a.ne,not_lt_of_ge a.le]
    · subst j
      have h : g i.castSucc = f (A.σ i x) := by
        unfold g
        rw [← AddCommGrpCat.comp_apply (A.σ i) (A.δ i.castSucc), A.δ_comp_σ_self,
          AddCommGrpCat.id_apply]
      simp [h,v]
    · simp [a,a.ne']
  rw [Finset.sum_congr rfl (fun j _ => e j)]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (congrArg (· + v) (tail_zero i (A.σ i x) f hf prev)).trans (zero_add _)

private theorem older (i : Fin (p+1)) (f : A.obj (op ⦋p+1⦌) → Q)
    (prev : ∀ k : Fin (p+1), k < i → ∀ y, f (A.σ k y) = 0)
    (k : Fin (p+1)) (hk : k < i) (x : A.obj (op ⦋p⦌)) :
    diff A Q p (fun y => f (A.σ i y)) (A.σ k x) = 0 := by
  cases p with
  | zero => omega
  | succ n =>
    let l : Fin (n+1) := ⟨i.val-1,by omega⟩
    let t : Fin (n+1) := ⟨k.val,by omega⟩
    have el : i = l.succ := by ext; simp [l]; omega
    have ek : k = t.castSucc := by ext; rfl
    rw [el] at prev ⊢
    rw [ek]
    let g (y : A.obj (op ⦋n+1⦌)) := f (A.σ l.succ y)
    have van (j : Fin (n+1)) (h : j ≤ t) (z) : g (A.σ j z) = 0 :=
      one_more f l prev j (h.trans (show t ≤ l by change k.val ≤ i.val - 1; omega)) z
    let b (j : Fin (n+3)) := g (A.δ j (A.σ t.castSucc x))
    have m : b t.castSucc.castSucc = b t.castSucc.succ := by
      simp only [b,← AddCommGrpCat.comp_apply,A.δ_comp_σ_self,A.δ_comp_σ_succ]
    change alt b = 0
    rw [paired t.castSucc b (fun j hj => before t j hj x g (fun k a => van k a.le)) m]
    apply Finset.sum_eq_zero
    intro j _
    by_cases a : t.castSucc < j
    · have e : b j.succ = 0 := by
        unfold b
        rw [← AddCommGrpCat.comp_apply,A.δ_comp_σ_of_gt a,AddCommGrpCat.comp_apply]
        exact van t le_rfl _
      simp [e]
    · rw [ite_eq_right a]

theorem normalize (A : SimplicialObject AddCommGrpCat.{0}) (Q : Type) [AddCommGroup Q]
    (p : ℕ) (f : A.obj (op ⦋p+1⦌) → Q) (hf : diff A Q (p+1) f = 0) :
    ∃ b : A.obj (op ⦋p⦌) → Q, ∀ (i : Fin (p+1)) (x : A.obj (op ⦋p⦌)),
      (f - diff A Q p b) (A.σ i x) = 0 := by
  suffices aux : ∀ n : ℕ, n ≤ p+1 → ∃ b : A.obj (op ⦋p⦌) → Q,
      ∀ i : Fin (p+1), i.val < n → ∀ x, (f - diff A Q p b) (A.σ i x) = 0 by
    obtain ⟨b,hb⟩ := aux (p+1) le_rfl
    exact ⟨b,fun i => hb i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    intro hn
    obtain ⟨b,hb⟩ := ih (by omega)
    let i : Fin (p+1) := ⟨n,hn⟩
    let g := f - diff A Q p b
    have prev : ∀ k : Fin (p+1), k < i → ∀ y, g (A.σ k y) = 0 := hb
    have hg : diff A Q (p+1) g = 0 := by
      unfold g
      rw [map_sub,hf,diff_sq,sub_zero]
    let c : A.obj (op ⦋p⦌) → Q := fun y => g (A.σ i y)
    refine ⟨b + (-1 : ℤ)^i.val • c,?_⟩
    intro k hk x
    rw [map_add, map_zsmul, ← sub_sub]
    change g (A.σ k x) - (-1 : ℤ)^i.val • (diff A Q p c (A.σ k x)) = 0
    rcases lt_or_eq_of_le (show k ≤ i from Nat.le_of_lt_succ hk) with h|h
    · have e : diff A Q p c (A.σ k x) = 0 := older i g prev k h x
      rw [prev k h x,e,smul_zero,sub_zero]
    · subst k
      have e : diff A Q p c (A.σ i x) = (-1 : ℤ)^i.val • g (A.σ i x) :=
        diagonal i x g hg prev
      rw [e,← mul_zsmul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul, sub_self]

end Braiding.Time.DK

#print axioms Braiding.Time.DK.normalize
