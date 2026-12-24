import Braiding.GeneralRegionCarrier

/-!
# Split injection from region-local to all-face multipliers

A region table reads the cochain pulled back along the flag subdivision.
Conversely a table on a completed face reads its arguments in a common
region by the return carrier. Both operations act on physical fields as
well as translations and respect the quotient by local changes of basis.
-/
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport Extension
variable {V I G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} (D : Cover X I)
variable [LinearOrder (NonemptySimplex X)] [Fintype (NonemptySimplex X)]
variable [Fintype I] [Fintype (NonemptySimplex D.faceCompletion)]

omit [LinearOrder V] [Fintype V] [LinearOrder (NonemptySimplex X)] [Fintype I]
  [Fintype (NonemptySimplex D.faceCompletion)] in
theorem block_exists (b : V) (i : I) :
    ∃ F : NonemptySimplex D.faceCompletion,
      ∀ a : NonemptySimplex X, a.val ∈ D.faces i → a ∈ F.val := by
  classical
  let S := Finset.univ.filter (fun a : NonemptySimplex X => a.val ∈ D.faces i)
  have mem (a : NonemptySimplex X) (ha : a.val ∈ D.faces i) : a ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  by_cases hn : S.Nonempty
  · exact ⟨⟨S,hn,i,fun _ h => (Finset.mem_filter.mp h).2⟩,mem⟩
  · let c : NonemptySimplex X := ⟨{b},X.singleton_mem b⟩
    exact ⟨⟨{c},D.faceCompletion.singleton_mem _⟩,fun a ha => (hn ⟨a,mem a ha⟩).elim⟩

def toFaceCompletion (n : ℕ) (b : V) :
    ReadMap (D.data (G:=G) n) (facetRestrictionData (G:=G) D.faceCompletion n) := by
  let A := D.subdivide
  let U := D.data (G:=G) n
  let L := facetRestrictionData (G:=G) D.faceCompletion n
  let j (i : I) := (D.block_exists b i).choose
  have loc (i : I) (k : ℕ) (σ : D.cells k i) (τ : Simplex D.faceCompletion k)
      (hτ : τ.val ∈ A.region (face σ.val)) : τ.val ⊆ (j i).val := by
    intro a ha
    change τ.val ∈ flags (face σ.val) at hτ
    exact (D.block_exists b i).choose_spec a
      (D.down i _ σ.property _ (hτ.2.2 a ha) (X.isRelLowerSet_faces a.property).1)
  have r (i : I) := factor (L.primitiveRes (j i))
    (fun x => U.primitiveRes i (A.extendMove n x)) (by
      intro u v h
      apply Finsupp.ext
      intro σ
      apply A.extendMove_local σ.val
      intro τ hτ
      exact DFunLike.congr_fun h ⟨τ,loc i n σ τ hτ⟩)
  have p (i : I) := factor (L.physicalRes (j i))
    (fun x => U.physicalRes i (A.extendState n x)) (by
      intro u v h
      apply Finsupp.ext
      intro σ
      apply A.extendState_local σ.val
      intro τ hτ
      exact DFunLike.congr_fun h ⟨τ,loc i (n+1) σ τ hτ⟩)
  exact ⟨A.extendMove n,A.extendState n,A.extend_square,j,
    fun i => (r i).choose,fun i => (p i).choose,
    fun i => (r i).choose_spec,fun i => (p i).choose_spec⟩

def fromFaceCompletion (n : ℕ) (hg : D.Good) :
    ReadMap (facetRestrictionData (G:=G) D.faceCompletion n) (D.data (G:=G) n) := by
  let C := D.collapse hg
  let j := fun σ : NonemptySimplex D.faceCompletion => σ.property.2.choose
  have sub (σ : NonemptySimplex D.faceCompletion) : C.region σ ⊆ D.faces (j σ) :=
    D.return_local σ _ σ.property.2.choose_spec
  let L := facetRestrictionData (G:=G) D.faceCompletion n
  let M := D.data (G:=G) n
  have r (σ : NonemptySimplex D.faceCompletion) := factor (M.primitiveRes (j σ))
    (fun x => L.primitiveRes σ (C.extendMove n x))
  have p (σ : NonemptySimplex D.faceCompletion) := factor (M.physicalRes (j σ))
    (fun x => L.physicalRes σ (C.extendState n x))
  have r' (σ : NonemptySimplex D.faceCompletion) := r σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    apply C.extendMove_local τ.val
    intro a ha
    exact DFunLike.congr_fun h ⟨a,sub σ (C.mono (σ:=face τ.val) τ.property ha)⟩)
  have p' (σ : NonemptySimplex D.faceCompletion) := p σ (by
    intro u v h
    apply Finsupp.ext
    intro τ
    apply C.extendState_local τ.val
    intro a ha
    exact DFunLike.congr_fun h ⟨a,sub σ (C.mono (σ:=face τ.val) τ.property ha)⟩)
  exact ⟨C.extendMove n,C.extendState n,C.extend_square,j,
    fun σ => (r' σ).choose,fun σ => (p' σ).choose,
    fun σ => (r' σ).choose_spec,fun σ => (p' σ).choose_spec⟩

theorem faceCompletion_leftInverse (n : ℕ) (b : V) (hg : D.Good) :
    Function.LeftInverse (D.fromFaceCompletion (G:=G) n hg).onClasses
      (D.toFaceCompletion (G:=G) n b).onClasses :=
  (D.toFaceCompletion (G:=G) n b).leftInverse (D.fromFaceCompletion n hg)
    (D.subdivide.split_move _ (D.subordinate hg) (thin X))
    (D.subdivide.split_state _ (D.subordinate hg) (thin X))

theorem faceCompletion_injective (n : ℕ) (b : V) (hg : D.Good) :
    Function.Injective (D.toFaceCompletion (G:=G) n b).onClasses :=
  (D.faceCompletion_leftInverse n b hg).injective

end Braiding.Cover

#print axioms Braiding.Cover.faceCompletion_leftInverse
#print axioms Braiding.Cover.faceCompletion_injective
