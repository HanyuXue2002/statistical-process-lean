import Braiding.GeneralRegion

/-! Flags are precisely those nonempty sets of face vertices for which
every nonempty subset has a largest face. Such a subset has a canonical
carrier, even for a non-induced cover. -/
noncomputable section
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain Extension

variable {V I : Type} {X : AbstractSimplicialComplex V} (D : Cover X I)

def Flag (F : Finset (NonemptySimplex X)) : Prop :=
  ∀ H : Finset (NonemptySimplex X), H ⊆ F → H.Nonempty →
    ∃ m ∈ H, ∀ a ∈ H, a.val ⊆ m.val

theorem Flag.lower {F H : Finset (NonemptySimplex X)} (h : Flag F) (sub : H ⊆ F) :
    Flag H := fun S hS hne => h S (hS.trans sub) hne

theorem flag_single (σ : NonemptySimplex X) : Flag {σ} := by
  intro H hH hn
  obtain ⟨a,ha⟩ := hn
  have eq := Finset.mem_singleton.mp (hH ha)
  subst a
  refine ⟨σ,ha,?_⟩
  intro b hb
  rw [Finset.mem_singleton.mp (hH hb)]

def flags (σ : NonemptySimplex X) : Set (Finset (NonemptySimplex X)) :=
  {F | F.Nonempty ∧ Flag F ∧ ∀ a ∈ F, a.val ⊆ σ.val}

theorem flags_inside (σ : NonemptySimplex X) :
    ∀ F ∈ flags σ, F ∈ D.faceCompletion := by
  obtain ⟨i,hi⟩ := D.covers σ.val σ.property
  exact fun _ h => ⟨h.1,i,fun a ha =>
    D.down i σ.val hi _ (h.2.2 a ha) (X.isRelLowerSet_faces a.property).1⟩

theorem flags_down (σ : NonemptySimplex X) :
    ∀ F ∈ flags σ, ∀ H : Finset (NonemptySimplex X), H ⊆ F → H.Nonempty → H ∈ flags σ :=
  fun _ h _ sub hn => ⟨hn,h.2.1.lower sub,fun a ha => h.2.2 a (sub ha)⟩

theorem flags_single (σ : NonemptySimplex X) : {σ} ∈ flags σ :=
  ⟨Finset.singleton_nonempty _,flag_single _,by simp⟩

variable [LinearOrder (NonemptySimplex X)]

theorem flags_cone (σ : NonemptySimplex X) : ∀ F ∈ flags σ, insert σ F ∈ flags σ := by
  intro F h
  have top : ∀ a ∈ insert σ F, a.val ⊆ σ.val := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact Finset.Subset.refl _
    · exact h.2.2 a ha
  refine ⟨Finset.insert_nonempty _ _,?_,top⟩
  intro H sub hn
  by_cases mem : σ ∈ H
  · exact ⟨σ,mem,fun a ha => top a (sub ha)⟩
  · exact h.2.1 H (fun a ha =>
      (Finset.mem_insert.mp (sub ha)).resolve_left (fun e => mem (e ▸ ha))) hn

variable [LinearOrder V]

omit [LinearOrder (NonemptySimplex X)] in
theorem gathered (F : NonemptySimplex D.faceCompletion) (hf : Flag F.val) :
    D.gather F ∈ X ∧ ∀ i ∈ D.faceMembers F, D.gather F ∈ D.faces i := by
  obtain ⟨m,hm,top⟩ := hf F.val (Finset.Subset.refl _) F.property.1
  have eq : D.gather F = m.val := Finset.Subset.antisymm
    ((D.gather_le F m.val).mpr top)
    ((D.gather_le F _).mp (Finset.Subset.refl _) m hm)
  rw [eq]
  exact ⟨m.property,fun _ hi => hi m hm⟩

end Braiding.Cover
