import Formalization.Transport.NormalizedTables
import Formalization.Transport.Presentation
import Formalization.Transport.PhaseSeparation
noncomputable section
namespace Braiding
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport

private theorem regroup {I J : Type*} [Fintype I] [Fintype J]
    {K : J → Type*} (r : I → J) (g : ∀ i, K (r i) → Phase) :
    ∃ f : ∀ j, K j → Phase, ∀ x : ∀ j, K j, (∑ i, g i (x (r i))) = ∑ j, f j (x j) := by
  classical
  refine ⟨fun j k => ∑ i, if h : r i = j then g i (h.symm ▸ k) else 0,fun x => ?_⟩
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (r i)]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Fintype F]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable {C' B' J : Type*} [AddCommGroup C'] [AddCommGroup B'] [Fintype J]
variable {T P : J → Type*} [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (P i)]
variable {δ : C' →+ B'}
variable (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d)
variable (M : FacetRestrictionData (Facet:=J) (CAt:=T) (BAt:=P) δ)
abbrev Classes := Quotient (localEquivalence L)

structure ReadMap where
  move : C' →+ C
  state : B' →+ B
  square : ∀ s, state (δ s) = d (move s)
  carrier : F → J
  label : ∀ i, T (carrier i) → S i
  field : ∀ i, P (carrier i) → A i
  readMove : ∀ i s, label i (M.primitiveRes (carrier i) s) = L.primitiveRes i (move s)
  readState : ∀ i a, field i (M.physicalRes (carrier i) a) = L.physicalRes i (state a)

namespace ReadMap
variable {L M} (r : ReadMap L M)

theorem edge (f : OneSlot S A → Phase) :
    ∃ g : OneSlot T P → Phase, ∀ s a,
      evaluate f (edgeRead L (r.move s) (r.state a)) = evaluate g (edgeRead M s a) := by
  classical
  obtain ⟨g,hg⟩ := regroup (K:=fun j => T j × P j) r.carrier
    (fun i x => if r.label i x.1 = 0 then 0 else f ⟨i,r.label i x.1,r.field i x.2⟩)
  refine normalized_one M _ (by simp [edgeRead]) (fun j s a => g j (s,a)) ?_
  intro s a
  rw [← hg (fun j => (M.primitiveRes j s,M.physicalRes j a))]
  simp only [edgeRead,map_sum,r.readMove,r.readState]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

def pull (c : Multiplier L) : Multiplier M where
  value x := c.value (r.move x.1,r.move x.2.1,r.state x.2.2)
  assoc u t s a := by
    simpa only [map_add,r.square] using c.assoc (r.move u) (r.move t) (r.move s) (r.state a)
  zz z w a hz hw := c.zz _ _ _ (by rw [← r.square,hz,map_zero]) (by rw [← r.square,hw,map_zero])
  localTable := by
    classical
    obtain ⟨f,hf⟩ := c.localTable
    obtain ⟨g,hg⟩ := regroup (K:=fun j => T j × T j × P j) r.carrier
      (fun i x => if r.label i x.1 = 0 ∨ r.label i x.2.1 = 0 then 0 else
        f ⟨i,r.label i x.1,r.label i x.2.1,r.field i x.2.2⟩)
    refine normalized_two M _ (by simp) (by simp) (fun j t s a => g j (t,s,a)) ?_
    intro t s a
    rw [hf,← hg (fun j => (M.primitiveRes j t,M.primitiveRes j s,M.physicalRes j a))]
    simp only [triangleRead,map_sum,r.readMove,r.readState]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp

theorem basis {c c' : Multiplier L} (h : Equivalent L c.value c'.value) :
    Equivalent M (r.pull c).value (r.pull c').value := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := r.edge f
  refine ⟨g,fun t s a => ?_⟩
  simp only [pull,hf,← hg,map_add,r.square]

def onClasses : Classes L → Classes M :=
  Quotient.map r.pull (fun c c' h =>
    (classCharacter_eq_iff M _ _).mpr (r.basis ((classCharacter_eq_iff L c c').mp h)))

theorem leftInverse (e : ReadMap M L)
    (h : Function.LeftInverse r.move e.move) (k : Function.LeftInverse r.state e.state) :
    Function.LeftInverse e.onClasses r.onClasses := by
  intro a
  induction a using Quotient.inductionOn with | _ c =>
    apply Quotient.sound
    apply (classCharacter_eq_iff L _ _).mpr
    apply (equivalent_iff L _ _).mpr
    have eq : (e.pull (r.pull c)).value = c.value := by
      funext x
      simp only [pull,h _,k _]
    rw [eq]
    exact fun _ _ => rfl

end ReadMap

theorem factor {U W Z : Type*} [Nonempty Z] (p : U → W) (q : U → Z)
    (h : ∀ u v, p u = p v → q u = q v) :
    ∃ f : W → Z, ∀ u, f (p u) = q u := by
  classical
  refine ⟨fun w => if hw : ∃ x, p x = w then q hw.choose else Classical.arbitrary _,fun u => ?_⟩
  dsimp only
  split
  · next hu => exact h _ _ hu.choose_spec
  · next hu => exact (hu ⟨u,rfl⟩).elim

end Braiding
