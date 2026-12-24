import Formalization.Transport.WordSeparation
import Formalization.Transport.NormalizedTables

/-!
Theorem 2.7 of Generalized_Braiding. Use the original signed words and
facet reads, but impose no symmetry at all on the stabilizer multiplier.
The invariant-word hypothesis concerns the given table and all of its
rephasings. In particular it need not quantify over unrelated multipliers.
-/
noncomputable section
namespace Braiding.Source
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport

variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Fintype F]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d)

/-- Definition 2.4, before adding (ZZ). -/
structure LocalProduct where
  value : Triangle C B → Phase
  localTable : ∃ f : TwoSlot S A → Phase, ∀ x, value x = evaluate f (triangleRead L x)
  assoc : ∀ r t s a, value (t,s,a) + value (r,s+t,a) =
    value (r,t,a+d s) + value (t+r,s,a)

variable {L}

def forgetZZ (c : Multiplier L) : LocalProduct L :=
  ⟨c.value, c.localTable, c.assoc⟩

/-- The second component records the coefficient after factoring out the net
translation. An inverse edge subtracts the phase at its forward source. -/
def step (c : Triangle C B → Phase) (a : B) (p : C × Phase) (x : C × Bool) :
    C × Phase :=
  if x.2 then (p.1+x.1, p.2+c (x.1,p.1,a))
  else (p.1-x.1, p.2-c (x.1,p.1-x.1,a))

def run (c : Triangle C B → Phase) (a : B) (w : Word C) : C × Phase :=
  w.foldl (step c a) (0,0)

theorem run_forgetZZ (c : Multiplier L) (a : B) (w : Word C) :
    run (forgetZZ c).value a w = w.foldl (hop c a) (0,0) := rfl

def rephase (c : Triangle C B → Phase) (f : OneSlot S A → Phase)
    (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d) :=
  c + curvature (d:=d) (fun s a => evaluate f (edgeRead L s a))

/-- Zero net label and invariance under every simultaneous local change. -/
def StatisticalAt (c : LocalProduct L) (w : Word C) (a : B) : Prop :=
  (run c.value a w).1 = 0 ∧
  ∀ f, run (rephase c.value f L) a w = run c.value a w

def Statistical (c : LocalProduct L) (w : Word C) : Prop :=
  ∀ a, StatisticalAt c w a

theorem commutator_local (c : LocalProduct L) (r : C) :
    ∃ g : OneSlot S A → Phase, ∀ s a,
      c.value (s,r,a) - c.value (r,s,a) = evaluate g (edgeRead L s a) := by
  classical
  obtain ⟨f,hf⟩ := c.localTable
  let g := fun k : OneSlot S A => if L.primitiveRes k.1 r=0 then 0 else
    f ⟨k.1,k.2.1,L.primitiveRes k.1 r,k.2.2⟩ - f ⟨k.1,L.primitiveRes k.1 r,k.2.1,k.2.2⟩
  refine ⟨g,fun s a => ?_⟩
  rw [hf,hf]
  simp only [triangleRead,edgeRead,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : L.primitiveRes i s=0 <;> by_cases hr : L.primitiveRes i r=0 <;> simp [g,hs,hr]

/-- A translate of the initial sector is a single local basis change. -/
theorem translated (c : LocalProduct L) (r : C) :
    ∃ f, ∀ t s a, rephase c.value f L (t,s,a) = c.value (t,s,a+d r) := by
  obtain ⟨f,hf⟩ := commutator_local c r
  refine ⟨f,fun t s a => ?_⟩
  simp only [rephase,Pi.add_apply,curvature,← hf]
  have h₁ := c.assoc t s r a
  have h₂ := c.assoc t r s a
  have h₃ := c.assoc r t s a
  rw [add_comm r s] at h₁
  rw [add_comm r t] at h₂
  linear_combination (norm := abel) h₁ - h₂ + h₃

/-- Independence on the entire orbit even if invariance was only tested at a. -/
theorem on_orbit {c : LocalProduct L} {w : Word C} {a : B}
    (hw : StatisticalAt c w a) (r : C) :
    run c.value (a+d r) w = (0,(run c.value a w).2) := by
  obtain ⟨f,hf⟩ := translated c r
  have e : step c.value (a+d r) = step (rephase c.value f L) a := by
    funext p x
    simp only [step,hf]
  rw [show run c.value (a+d r) w = run (rephase c.value f L) a w by
        unfold run; rw [e], hw.2 f]
  exact Prod.ext hw.1 rfl

/-- Theorem 2.7. The value in the signed-word normal form is exactly a
scalar multiple of the identity, with one phase for all configurations. -/
theorem initial_state_independent (hd : Function.Surjective d)
    (c : LocalProduct L) (w : Word C) (hw : Statistical c w) :
    ∃ p : Phase, ∀ a, run c.value a w = (0,p) := by
  refine ⟨(run c.value 0 w).2,fun a => ?_⟩
  obtain ⟨r,rfl⟩ := hd a
  simpa only [zero_add] using on_orbit (hw 0) r

end Braiding.Source
