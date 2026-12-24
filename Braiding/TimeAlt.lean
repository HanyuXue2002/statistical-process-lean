import Braiding.Time
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators

noncomputable section
namespace Braiding.Time
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {k s : ℕ}

theorem alt_succ (f : Fin (k+1) → A) : alt f = f 0 - alt (fun i => f i.succ) := by
  unfold alt
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_zsmul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_zsmul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem map_alt (φ : A →+ B) (f : Fin k → A) : φ (alt f) = alt (fun i => φ (f i)) := by
  simp only [alt,map_sum,map_zsmul]

theorem alt_sq (f : Fin (k+3) → Fin (k+2) → A)
    (h : ∀ (i : Fin (k+3)) (j : Fin (k+2)), f (i.succAbove j) (j.predAbove i) = f i j) :
    alt (fun i => alt (fun j => f i j)) = 0 := by
  classical
  simp only [alt,Finset.smul_sum,← Finset.sum_product',Finset.univ_product_univ]
  apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2,p.2.predAbove p.1))
  · rintro ⟨i,j⟩ _
    dsimp
    rw [h,← mul_zsmul,← mul_zsmul,← pow_add,← pow_add]
    rcases lt_or_ge j.castSucc i with a|a
    · rw [Fin.succAbove_of_castSucc_lt _ _ a,Fin.predAbove_of_castSucc_lt _ _ a]
      have he : i.val + j.val = j.castSucc.val + (i.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) a))).val + 1 := by
        simp only [Fin.val_castSucc,Fin.val_pred]; omega
      rw [he,pow_succ,mul_neg_one,neg_zsmul,neg_add_cancel]
    · rw [Fin.succAbove_of_le_castSucc _ _ a,Fin.predAbove_of_le_castSucc _ _ a]
      simp only [Fin.val_succ,Fin.coe_castPred]
      rw [show j.val+1+i.val=i.val+j.val+1 by omega,pow_succ,mul_neg_one,neg_zsmul,add_neg_cancel]
  · intro p _ _
    exact fun h' => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h')
  · intro p _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2) (Fin.predAbove_predAbove_succAbove p.1 p.2)
  · intros; exact Finset.mem_univ _

theorem alt_alt_zero (f : Emb k s → A) (e : Emb (k+2) s) :
    alt (fun i => alt (fun j => f ((del j).trans ((del i).trans e)))) = 0 := by
  apply alt_sq
  intro i j
  apply congrArg f
  ext l : 1
  exact congrArg e (Fin.succAbove_succAbove_succAbove_predAbove i j l)

theorem faces_zero {C : Complex} (f : Label C k → A) (x : Label C (k+2)) :
    alt (fun i => alt (fun j => f (Label.face j (Label.face i x)))) = 0 := by
  exact alt_alt_zero (fun e => f (x.restrict e)) (RelEmbedding.refl _)

end Braiding.Time
