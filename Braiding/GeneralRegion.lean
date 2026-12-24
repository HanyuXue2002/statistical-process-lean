import Braiding.Transfer

/-! The completion of a cover using its nonempty faces as vertices. A
region sees exactly its own faces, also for non-induced subcomplexes. -/
noncomputable section
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain Extension

variable {V I : Type} {X : AbstractSimplicialComplex V} (D : Cover X I)

def faceCompletion : AbstractSimplicialComplex (NonemptySimplex X) where
  faces := {σ | σ.Nonempty ∧ ∃ i, ∀ a ∈ σ, a.val ∈ D.faces i}
  isRelLowerSet_faces := by
    rintro σ ⟨hne,i,hi⟩
    exact ⟨hne,fun τ h hτ => ⟨hτ,i,fun a ha => hi a (h ha)⟩⟩
  singleton_mem a := by
    obtain ⟨i,hi⟩ := D.covers a.val a.property
    exact ⟨Finset.singleton_nonempty _,i,by simpa using hi⟩

def faceMembers (F : NonemptySimplex D.faceCompletion) : Set I :=
  {i | ∀ a ∈ F.val, a.val ∈ D.faces i}

theorem faceMembers_nonempty (F : NonemptySimplex D.faceCompletion) :
    (D.faceMembers F).Nonempty := F.property.2

variable [LinearOrder V] [Fintype V]
variable [LinearOrder (NonemptySimplex X)] [Fintype (NonemptySimplex X)]

def subfaces (σ : NonemptySimplex X) : Finset (NonemptySimplex X) :=
  Finset.univ.filter fun τ => τ.val ⊆ σ.val

omit [LinearOrder (NonemptySimplex X)] [Fintype V] in
@[simp] theorem mem_subfaces (σ τ : NonemptySimplex X) :
    τ ∈ subfaces σ ↔ τ.val ⊆ σ.val := by simp [subfaces]

omit [LinearOrder (NonemptySimplex X)] [Fintype V] in
theorem subfaces_mem (σ : NonemptySimplex X) :
    subfaces σ ∈ D.faceCompletion := by
  obtain ⟨i,hi⟩ := D.covers σ.val σ.property
  exact ⟨⟨σ,(mem_subfaces σ σ).mpr (Finset.Subset.refl _)⟩,i,
    fun a ha => D.down i _ hi _ ((mem_subfaces σ a).mp ha)
      (X.isRelLowerSet_faces a.property).1⟩

def gather (F : NonemptySimplex D.faceCompletion) : Finset V :=
  F.val.biUnion Subtype.val

omit [LinearOrder (NonemptySimplex X)] [Fintype V] [Fintype (NonemptySimplex X)] in
theorem gather_le (F : NonemptySimplex D.faceCompletion) (σ : Finset V) :
    D.gather F ⊆ σ ↔ ∀ a ∈ F.val, a.val ⊆ σ := by
  constructor
  · intro h a ha x hx
    exact h (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  · intro h x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact h a ha hx

omit [LinearOrder (NonemptySimplex X)] [Fintype V] [Fintype (NonemptySimplex X)] in
theorem gather_mono {F H : NonemptySimplex D.faceCompletion} (h : F.val ⊆ H.val) :
    D.gather F ⊆ D.gather H :=
  (D.gather_le F _).mpr fun a ha =>
    (D.gather_le H _).mp (Finset.Subset.refl _) a (h ha)

end Braiding.Cover
