import Braiding.TimeMarked
import Braiding.LinkMarked

/-! A single spatial simplex detects the class of a time-one current.
Equality is imposed only on the table at that simplex, for all input pairs. -/

noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain Descent

variable {V : Type} [LinearOrder V] [Fintype V] {C : Complex}
variable {R : View C V} {X : AbstractSimplicialComplex V} {r : ℕ}
variable {Q : Type} [AddCommGroup Q]

variable (K : ∀ s, R.Cut s) (hc : Constants X Q) (H : Link.SupportedExact X Q (r+1))
    (ht : (R.tables X Q).TimeExact)
    (Z : AddSubgroup (C.W 0)) (hz : Z = (C.d 0).range)
    (N : ∀ k, Simplex X k → AddSubgroup (C.W 0))
    (hn : ∀ k (σ : Simplex X k) a b, R.sees 0 σ.val a b ↔ a-b ∈ N k σ)
    (σ : Simplex X (r+1))

include K hc H ht hz hn

theorem simplex_detect (j : C.W 0 → Z → Simplex X (r+1) → Q)
    (loc : Local Z (N (r+1)) j) (law : Law Z j)
    (conserves : ∀ v z, incidence X Q (r+1) (j v z) = 0)
    (zeroOn : ∀ v z, j v z σ = 0) :
    ∃ l : C.W 0 → Simplex X r → Q, Reads (N r) l ∧ l 0 = 0 ∧
      (∀ v (τ : Simplex X r), τ.val ⊆ σ.val → l v τ = 0) ∧
      ∀ v z, j v z + incidence X Q r (l v - l (v+z.val)) = 0 := by
  obtain ⟨a,ha⟩ := (X.isRelLowerSet_faces σ.property.1).1
  have down : Down {τ | τ ⊆ σ.val} := fun _ hi _ sub _ => sub.trans hi
  refine marked_detect down ⟨a,Finset.singleton_subset_iff.mpr ha⟩ K hc
    (Link.relative_exact_of_face H σ) ht Z hz N hn j loc law conserves ?_
  intro v z τ hτ
  have eq : τ = σ := Subtype.ext (Finset.eq_of_subset_of_card_le hτ
    (by rw [σ.property.2,τ.property.2]))
  rw [eq,zeroOn]

theorem class_zero_of_simplex (j : (R.chart X Q Z hz N hn).flows (r+1))
    (zeroOn : ∀ v z, j.val v z σ = 0) :
    (j : (R.chart X Q Z hz N hn).FlowQuotient r) = 0 := by
  let A := R.chart X Q Z hz N hn
  obtain ⟨loc,law,conserves⟩ := (A.mem_flows (r+1) j.val).mp j.property
  obtain ⟨l,hl,h0,_,he⟩ :=
    simplex_detect K hc H ht Z hz N hn σ j.val loc law conserves zeroOn
  rw [QuotientAddGroup.eq_zero_iff]
  apply (A.decorations r).neg_mem_iff.mp
  refine (A.mem_decorations r (-j)).mpr ⟨l,hl,h0,?_⟩
  intro v z
  exact neg_eq_of_add_eq_zero_right (he v z)

theorem class_eq_of_simplex (j k : (R.chart X Q Z hz N hn).flows (r+1))
    (agree : ∀ v z, j.val v z σ = k.val v z σ) :
    (j : (R.chart X Q Z hz N hn).FlowQuotient r) = k := by
  apply sub_eq_zero.mp
  exact class_zero_of_simplex K hc H ht Z hz N hn σ (j-k)
    (fun v z => sub_eq_zero.mpr (agree v z))

end Braiding.Time.View

#print axioms Braiding.Time.View.class_eq_of_simplex
