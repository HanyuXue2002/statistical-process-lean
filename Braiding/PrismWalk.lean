import Braiding.PrismIntegral
import Formalization.Transport.PrismLocality

/-! Locality and closed translations of a single interval.
The generator computations are adapted from PrismLocality and PhysicalPrism
for arbitrary abelian coefficients. -/
noncomputable section
open CategoryTheory Opposite Simplicial
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain GeneralSphereT.PathAlgebra
open GeneralSphereT.Transport.Prism (Chains gen vertices vertices_gen spatialVertices EM layerLift
  Stretch walks affineField classifyingValue stringCochain_face layerOf segment extend_gen
  segment_walk vertices_segment classifyingValue_closed_shift)

variable {V Y G Q : Type} [AddCommGroup G] [AddCommGroup Q] [LinearOrder V] [Fintype V]
variable (X : AbstractSimplicialComplex V) (q d : ℕ)

omit [LinearOrder V] [Fintype V] in
theorem equal_on_walks {π : Y → V} {xs : List V} (f g : Chains Y →ₗ[ℤ] Q)
    (h : ∀ ys, Stretch xs (ys.map π) → f (gen ys) = g (gen ys)) {p : Chains Y} (hp : p ∈ walks π xs) :
    f p = g p := by
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨ys,hw,rfl⟩ := hp; exact h _ hw
  | zero => simp
  | add _ _ _ _ hx hy => simp [hx,hy]
  | smul _ _ _ hx => simp [hx]

omit [Fintype V] in
theorem facet_weights_local {I : Type*} {p : ℕ} (ω : EM G (q+1) p → Q) (σ : Simplex X d)
    (f g : I → Cochain X q G) (eq : ∀ i, restrictCochain X q ⟨σ.val,σ.property.1⟩ (f i) =
      restrictCochain X q ⟨σ.val,σ.property.1⟩ (g i))
    (ys : List (I × V)) (hw : Stretch (spatialVertices X d σ) (ys.map Prod.snd)) :
    let χ := pullCochain (affineField X q) ω
    (χ.comp (vertices (layerLift X q f))) (gen ys) = (χ.comp (vertices (layerLift X q g))) (gen ys) := by
  classical
  let χ := pullCochain (affineField X q) ω
  let lift (f : I → Cochain X q G) := layerLift X q f

  change χ (vertices (lift f) (gen ys)) = χ (vertices (lift g) (gen ys))
  rw [vertices_gen,vertices_gen]
  simp only [χ,pullCochain,gen,evaluate_single,one_zsmul]
  by_cases h : ys.length=p+1
  · let arr : Fin (p+1) → I × V := fun i => ys.get (i.cast h.symm)
    have ha : List.ofFn arr = ys := by
      apply List.ext_getElem
      · simp [h]
      · intro i hi hi'; rw [List.getElem_ofFn]; rfl
    rw [← ha,List.map_ofFn,List.map_ofFn,homogeneous_ofFn,homogeneous_ofFn]
    apply congrArg ω
    unfold classifyingValue
    congr 2
    apply Finsupp.ext
    intro s
    obtain ⟨b,rfl⟩ := (GeneralSphereT.DoldKanExplicitBridge.faceEmbeddingEquivSimplex p q).surjective s
    rw [stringCochain_face,stringCochain_face]
    let faces := Finset.univ.image (fun j => (arr (b j)).2)
    have sub : faces ⊆ σ.val := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      have mem : (arr (b j)).2 ∈ ys.map Prod.snd := by rw [← ha,List.map_ofFn]; exact List.mem_ofFn.mpr ⟨b j,rfl⟩
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp (hw.mem mem)
      rw [← hk]
      exact σ.val.orderEmbOfFin_mem σ.property.2 k
    change (if he : faces ∈ X ∧ faces.card=q+1 then f (arr (b 0)).1 ⟨faces,he⟩ else 0) =
      (if he : faces ∈ X ∧ faces.card=q+1 then g (arr (b 0)).1 ⟨faces,he⟩ else 0)
    split <;> rename_i he
    · exact DFunLike.congr_fun (eq (arr (b 0)).1) ⟨⟨faces,he⟩,sub⟩
    · rfl
  · simp [homogeneous,h]

theorem weight_shift_on {p : ℕ} (ω : EM G (q+1) p → Q) (z : Cochain X q G)
    (hz : coboundary X q z=0) (σ : NonemptySimplex X) (xs : List V)
    (sorted : xs.Pairwise (· ≤ ·)) (hm : ∀ y ∈ xs, y ∈ σ.val) (ys : List (Cochain X q G × V))
    (hw : Stretch xs (ys.map Prod.snd)) :
    let ψ := pullCochain (affineField X q) ω
    let shift := fun y : Cochain X q G × V => (y.1+z,y.2)
    ψ (vertices shift (gen ys)) = ψ (gen ys) := by
  classical
  dsimp only
  rw [vertices_gen]
  simp only [pullCochain,gen,evaluate_single,one_zsmul]
  by_cases h : ys.length=p+1
  · let arr : Fin (p+1) → Cochain X q G × V := fun i => ys.get (i.cast h.symm)
    have ha : List.ofFn arr = ys := by
      apply List.ext_getElem
      · simp [h]
      · intro i hi hi'
        rw [List.getElem_ofFn]
        rfl
    rw [← ha,List.map_ofFn,homogeneous_ofFn,homogeneous_ofFn]
    let v := fun i => (arr i).2
    have hw' : Stretch xs (List.ofFn v) := by
      rw [← ha,List.map_ofFn] at hw
      exact hw
    have mono : Monotone v := by
      intro i j hij
      rcases hij.eq_or_lt with rfl|e
      · exact le_rfl
      · exact List.pairwise_ofFn.mp (hw'.pairwise sorted) e
    let vv : Fin (p+1) →o V := ⟨v,mono⟩
    have sub : orderedSimplexSupport vv ⊆ σ.val := by
      intro y hy
      obtain ⟨i,rfl⟩ := (mem_orderedSimplexSupport vv y).mp hy
      have m := hw'.mem (List.mem_ofFn.mpr ⟨i,rfl⟩)
      exact hm _ m
    let x : (orderedComplexSSet X) _⦋p⦌ := ⟨vv,(X.isRelLowerSet_faces σ.property).2 sub
      (Finset.image_nonempty.mpr Finset.univ_nonempty)⟩
    exact congrArg ω (classifyingValue_closed_shift X q (fun i => (arr i).1) x z hz)
  · simp [homogeneous,h]

theorem weight_shift {p : ℕ} (ω : EM G (q+1) p → Q) (z : Cochain X q G)
    (hz : coboundary X q z=0) (σ : Simplex X d) (ys : List (Cochain X q G × V))
    (hw : Stretch (spatialVertices X d σ) (ys.map Prod.snd)) :
    let ψ := pullCochain (affineField X q) ω
    let shift := fun y : Cochain X q G × V => (y.1+z,y.2)
    ψ (vertices shift (gen ys)) = ψ (gen ys) := by
  apply weight_shift_on X q ω z hz ⟨σ.val,σ.property.1⟩ _ _ _ ys hw
  · exact List.pairwise_ofFn.mpr (fun _ _ h => (σ.val.orderEmbOfFin σ.property.2).monotone h.le)
  · intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact σ.val.orderEmbOfFin_mem σ.property.2 i

omit [Fintype V] in
theorem integral_local (ν : EM G (q+1) (d+1) → Q) (σ : Simplex X d)
    (a b a' b' : Cochain X q G)
    (ha : ∀ τ : Simplex X q, τ.val ⊆ σ.val → a τ = a' τ)
    (hb : ∀ τ : Simplex X q, τ.val ⊆ σ.val → b τ = b' τ) :
    integral X q d ν a b σ = integral X q d ν a' b' σ := by
  let f : Bool → Cochain X q G := fun i => if i then b else a
  let g : Bool → Cochain X q G := fun i => if i then b' else a'
  have eq : ∀ i, restrictCochain X q ⟨σ.val,σ.property.1⟩ (f i) =
      restrictCochain X q ⟨σ.val,σ.property.1⟩ (g i) := by
    intro i
    apply Finsupp.ext
    intro t
    cases i
    · exact ha t.val t.property
    · exact hb t.val t.property
  let χ := pullCochain (affineField X q) ν
  let lift := layerLift (G:=G) (I:=Bool) X q
  let lay (i : Bool) (x : V) := (i,x)
  have h := equal_on_walks (π:=Prod.snd) (χ.comp (vertices (lift f))) (χ.comp (vertices (lift g)))
    (facet_weights_local X q d ν σ f g eq)
    (segment_walk (a:=lay false) (b:=lay true) (fun _ => rfl) (fun _ => rfl) (spatialVertices X d σ))
  simp only [LinearMap.comp_apply,vertices_segment] at h
  unfold integral GeneralSphereT.Transport.Prism.segment
  rw [extend_gen,extend_gen]
  exact h

theorem integral_shift (ν : EM G (q+1) (d+1) → Q) (a b z : Cochain X q G)
    (hz : coboundary X q z = 0) :
    integral X q d ν (a+z) (b+z) = integral X q d ν a b := by
  funext σ
  let ψ := pullCochain (affineField X q) ν
  let shift := fun y : Cochain X q G × V => (y.1+z,y.2)
  have h := equal_on_walks (π:=Prod.snd) (ψ.comp (vertices shift)) ψ (weight_shift X q d ν z hz σ)
    (segment_walk (a:=layerOf X q a) (b:=layerOf X q b)
      (fun _ => rfl) (fun _ => rfl) (spatialVertices X d σ))
  rw [LinearMap.comp_apply,vertices_segment] at h
  unfold integral GeneralSphereT.Transport.Prism.segment
  rw [extend_gen,extend_gen]
  exact h

end Braiding.Interval
