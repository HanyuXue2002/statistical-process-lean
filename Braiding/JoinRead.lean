import Braiding.JoinBasic
import Braiding.LadderCaps
import Formalization.Transport.PhysicalPrism

/-! Read the reversed augmented spatial complex on ordered vertex lists.
The spatial coboundary on each sublist is the alternating list differential. -/

noncomputable section
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport.Prism

namespace Braiding.Time.Join
variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} {r m : ℕ}

theorem asFn {T : Type} (l : List T) (h : l.length = m) :
    ∃ f : Fin m → T, l = List.ofFn f := by
  subst m
  exact ⟨l.get,(List.ofFn_get l).symm⟩

omit [LinearOrder V] [Fintype V] in
theorem D_smul (c : ℤ) (f : List V → G) (v : List V) :
    D (fun l => c • f l) v = c • D f v := by
  induction v generalizing f with
  | nil => simp [D]
  | cons y ys ih => rw [D,D,ih,smul_sub]

def readList (X : AbstractSimplicialComplex V) (m : ℕ) (f : Cochain X m G) (v : List V) : G := by
  classical
  exact if hv : v.toFinset ∈ X ∧ v.toFinset.card = m+1 then f ⟨_,hv⟩ else 0

omit [Fintype V] in
theorem readList_ofFn (X : AbstractSimplicialComplex V) (m : ℕ) (f : Cochain X m G)
    (b : Fin (m+1) → V) :
    readList X m f (List.ofFn b) = spatialRead X m f b := by
  classical
  have h : (List.ofFn b).toFinset = Finset.univ.image b := by
    ext y
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_image,
      Finset.mem_univ, true_and]
  unfold readList
  rw [h]
  rfl

omit [Fintype V] in
theorem sublist_subset (σ : Simplex X r) {v : List V}
    (hv : v.Sublist (spatialVertices X r σ)) : v.toFinset ⊆ σ.val := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hv.subset (List.mem_toFinset.mp hy))
  exact σ.val.orderEmbOfFin_mem σ.property.2 i

omit [Fintype V] in
theorem readList_local {I : Finset V} {f g : Cochain X m G}
    (h : ∀ σ : Simplex X m, σ.val ⊆ I → f σ = g σ) {v : List V}
    (hv : v.toFinset ⊆ I) : readList X m f v = readList X m g v := by
  unfold readList
  split
  · exact h _ hv
  · rfl

open CategoryTheory Opposite Simplicial in
theorem readList_D (σ : Simplex X r) {v : List V} (hv : v.Sublist (spatialVertices X r σ))
    (len : v.length = m+2) (f : Cochain X m G) :
    D (readList X m f) v = readList X (m+1) (coboundary X m f) v := by
  obtain ⟨b,rfl⟩ := asFn v len
  have sorted : (spatialVertices X r σ).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ h => (σ.val.orderEmbOfFin σ.property.2).monotone h.le)
  let w : Fin (m+2) →o V := ⟨b, by
    intro i j hij
    rcases hij.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact List.pairwise_ofFn.mp (sorted.sublist hv) lt⟩
  have sub : orderedSimplexSupport w ⊆ σ.val := by
    intro y hy
    obtain ⟨i,rfl⟩ := (mem_orderedSimplexSupport w y).mp hy
    exact sublist_subset σ hv (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  let x : (orderedComplexSSet X) _⦋m+1⦌ :=
    ⟨w, (X.isRelLowerSet_faces σ.property.1).2 sub (Finset.image_nonempty.mpr Finset.univ_nonempty)⟩
  rw [D_ofFn]
  simp only [readList_ofFn]
  exact (spatialRead_d X m f x).symm

omit [Fintype V] in
theorem readList_zero (X : AbstractSimplicialComplex V) (m : ℕ) (v : List V) :
    readList X m (0 : Cochain X m G) v = 0 := by
  unfold readList
  split <;> rfl

def listHom (X : AbstractSimplicialComplex V) (m : ℕ) (v : List V) : Cochain X m G →+ G where
  toFun f := readList X m f v
  map_zero' := readList_zero X m v
  map_add' f g := by
    unfold readList
    split
    · rfl
    · exact (zero_add _).symm

end Braiding.Time.Join
