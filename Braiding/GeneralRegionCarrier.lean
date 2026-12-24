import Braiding.GeneralRegionFlags
import Braiding.GeneralRegionSplit
import Braiding.GoodFillingCone

/-!
# A strictly split chain comparison for arbitrary good covers

The forward map uses flags of faces. On a flag the return carrier is
the simplex of its largest element. On any other set of face vertices
the return carrier is the intersection of the corresponding regions.
This distinction is essential for non-induced members of the cover.
-/
noncomputable section
set_option maxHeartbeats 1000000
namespace Braiding
open GeneralSphereT.SimplicialCochain Extension

variable {V I : Type} [LinearOrder V] [Fintype V]
variable {X : AbstractSimplicialComplex V}

namespace Extension

def within (σ : Finset V) : Set (Finset V) := {τ | τ.Nonempty ∧ τ ⊆ σ}

theorem fill_within (σ : Finset V) (hm : σ ∈ X) (n : ℕ)
    (z : Chain X n) (hs : Supported (within σ) z) (hc : ReducedCycle X n z) :
    ∃ w : Chain X (n+1), Supported (within σ) w ∧ boundary X n w = z := by
  obtain ⟨a,ha⟩ := (X.isRelLowerSet_faces hm).1
  exact fill_of_cone (D:=within σ)
    (fun _ h => (X.isRelLowerSet_faces hm).2 h.2 h.1)
    (fun _ h _ sub ne => ⟨ne,sub.trans h.2⟩) a
    ⟨Finset.singleton_nonempty a,Finset.singleton_subset_iff.mpr ha⟩
    (fun _ h => ⟨Finset.insert_nonempty _ _, Finset.insert_subset ha h.2⟩)
    n z hs hc

theorem thin (X : AbstractSimplicialComplex V) : SupportMap.Thin X := by
  intro n σ z hs hc
  have hs' : Supported (within σ.val) z := by
    intro τ hn
    exact hs τ (fun h => hn ⟨(X.isRelLowerSet_faces τ.property.1).1,h⟩)
  obtain ⟨w,hw,he⟩ := fill_within σ.val σ.property.1 n z hs' hc
  have hz : w = 0 := by
    apply Finsupp.ext
    intro τ
    apply hw τ
    intro h
    have a := Finset.card_le_card h.2
    rw [σ.property.2,τ.property.2] at a
    omega
  rw [← he,hz,map_zero]

end Extension

namespace Cover
variable (D : Cover X I)
variable [LinearOrder (NonemptySimplex X)] [Fintype (NonemptySimplex X)]

def subdivide : SupportMap X D.faceCompletion where
  region := flags
  mono := fun {_ _} sub _ h => ⟨h.1,h.2.1,fun a ha => (h.2.2 a ha).trans sub⟩
  vertex σ := ⟨⟨{face σ},D.faceCompletion.singleton_mem _,by simp⟩,flags_single _⟩
  fill n σ := fill_of_cone (D.flags_inside (face σ)) (flags_down _)
    (face σ) (flags_single _) (flags_cone _) n

def returnRegion (F : NonemptySimplex D.faceCompletion) : Set (Finset V) := by
  classical
  exact if Flag F.val then within (D.gather F) else D.common (D.faceMembers F)

omit [LinearOrder (NonemptySimplex X)] [Fintype (NonemptySimplex X)] [Fintype V] in
theorem return_local (F : NonemptySimplex D.faceCompletion) (i : I)
    (hi : i ∈ D.faceMembers F) :
    D.returnRegion F ⊆ D.faces i := by
  intro τ h
  unfold returnRegion at h
  split at h
  · next hf => exact D.down i _ ((D.gathered F hf).2 i hi) _ h.2 h.1
  · exact h i hi

omit [LinearOrder (NonemptySimplex X)] [Fintype (NonemptySimplex X)] [Fintype V] in
theorem return_mono {F H : NonemptySimplex D.faceCompletion} (sub : F.val ⊆ H.val) :
    D.returnRegion F ⊆ D.returnRegion H := by
  classical
  intro τ h
  by_cases hh : Flag H.val
  · have hf := hh.lower sub
    unfold returnRegion at h ⊢
    rw [ite_eq_left hf] at h
    rw [ite_eq_left hh]
    exact ⟨h.1,h.2.trans (D.gather_mono sub)⟩
  · unfold returnRegion
    rw [ite_eq_right hh]
    exact fun i hi => D.return_local F i (fun a ha => hi a (sub ha)) h

def collapse (hg : D.Good) : SupportMap D.faceCompletion X where
  region := D.returnRegion
  mono := fun h => D.return_mono h
  vertex τ := by
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp τ.property.2
    have hf : Flag (face τ).val := by change Flag τ.val; rw [ha]; exact flag_single a
    obtain ⟨v,hv⟩ := (X.isRelLowerSet_faces (D.gathered _ hf).1).1
    refine ⟨⟨{v}, X.singleton_mem _, by simp⟩,?_⟩
    unfold returnRegion
    rw [ite_eq_left hf]
    exact ⟨Finset.singleton_nonempty v,Finset.singleton_subset_iff.mpr hv⟩
  fill n τ z hs hc := by
    unfold returnRegion at hs ⊢
    by_cases hf : Flag (face τ).val
    · rw [ite_eq_left hf] at hs ⊢
      exact fill_within _ (D.gathered _ hf).1 n z hs hc
    · rw [ite_eq_right hf] at hs ⊢
      exact D.fill_common hg _ (D.faceMembers_nonempty (face τ)) n z hs hc

theorem subordinate (hg : D.Good) : D.subdivide.Subordinate (D.collapse hg) := by
  intro n σ τ ht s hs
  change τ.val ∈ flags (face σ) at ht
  change s ∈ D.returnRegion (face τ) at hs
  unfold returnRegion at hs
  rw [ite_eq_left (show Flag (face τ).val from ht.2.1)] at hs
  exact hs.2.trans ((D.gather_le (face τ) σ.val).mpr ht.2.2)

theorem collapse_subdivide (hg : D.Good) {n : ℕ} (z : Chain X n) :
    (D.collapse hg).project n (D.subdivide.project n z) = z :=
  D.subdivide.split_project _ (D.subordinate hg) (thin X) z

end Cover
end Braiding

#print axioms Braiding.Cover.collapse_subdivide
