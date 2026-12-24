import Braiding.PrismFlow
import Formalization.Section4CochainMapNaturality

/-! Restricting the primitive and closed inputs along an ordered simplicial
embedding preserves the actual integrals on every simplex. These formulas
do not require any link conditions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Braiding.Interval.Spatial
open GeneralSphereT.SimplicialCochain Braiding.Time.Ladder
open GeneralSphereT.Transport.Prism (Chains gen vertices vertices_gen spatialVertices EM
  Stretch affineField classifyingValue stringCochain_face layerOf segment extend_gen
  segment_walk vertices_segment segmentList)
variable {V W G Q : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  [AddCommGroup G] [AddCommGroup Q] {X : AbstractSimplicialComplex V}
  {Y : AbstractSimplicialComplex W} (F : OrderedSimplicialMap X Y) (n p : ℕ)

theorem vertices_map (σ : Simplex X p) :
    spatialVertices Y p (F.mapSimplex σ) = (spatialVertices X p σ).map F := by
  obtain ⟨x,rfl⟩ := (nonDegenerateSimplexEquiv X p).surjective σ
  rw [← nonDegenerateSimplexEquiv_mapNonDegenerate, spatial_order, spatial_order, List.map_ofFn]
  rfl

omit [Fintype V] [Fintype W] in
private theorem segment_map {U : Type} (a b : W → U) (xs : List V) :
    segmentList a b (xs.map F) = segmentList (a ∘ F) (b ∘ F) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,segmentList,ih,List.map_map,Function.comp_apply]

private def left (x : Cochain Y n G × V) : Cochain X n G × V :=
  (F.pullback n x.1, x.2)

private def right (x : Cochain Y n G × V) : Cochain Y n G × W :=
  (x.1, F x.2)

omit [Fintype W] in
private theorem weights (ω : EM G (n+1) (p+1) → Q) (σ : Simplex X p)
    (ys : List (Cochain Y n G × V))
    (hw : Stretch (spatialVertices X p σ) (ys.map Prod.snd)) :
    (pullCochain (affineField X n) ω).comp (vertices (left F n)) (gen ys) =
      (pullCochain (affineField Y n) ω).comp (vertices (right F n)) (gen ys) := by
  classical
  rw [LinearMap.comp_apply,LinearMap.comp_apply,vertices_gen,vertices_gen]
  simp only [pullCochain,gen,evaluate_single,one_zsmul]
  by_cases h : ys.length = p+2
  · let u : Fin (p+2) → Cochain Y n G × V := fun i => ys.get (i.cast h.symm)
    have hu : List.ofFn u = ys := by
      apply List.ext_getElem
      · simp [h]
      · intro i _ _; rw [List.getElem_ofFn]; rfl
    rw [← hu,List.map_ofFn,List.map_ofFn,homogeneous_ofFn,homogeneous_ofFn]
    apply congrArg ω
    unfold classifyingValue
    congr 2
    apply Finsupp.ext
    intro s
    obtain ⟨e,rfl⟩ := (GeneralSphereT.DoldKanExplicitBridge.faceEmbeddingEquivSimplex
      (p+1) n).surjective s
    rw [stringCochain_face,stringCochain_face]
    let a := Finset.univ.image (fun i => (u (e i)).2)
    let b := Finset.univ.image (fun i => F (u (e i)).2)
    have hm : b = a.map F.toOrderEmbedding.toEmbedding := by
      simp [a,b,Finset.map_eq_image,Finset.image_image,Function.comp_def]
    have ha : a ∈ X := by
      refine (X.isRelLowerSet_faces σ.property.1).2 ?_
        (Finset.image_nonempty.mpr Finset.univ_nonempty)
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      have mem : (u (e i)).2 ∈ ys.map Prod.snd := by
        rw [← hu, List.map_ofFn]
        exact List.mem_ofFn.mpr ⟨e i,rfl⟩
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp (hw.mem mem)
      rw [← hk]
      exact σ.val.orderEmbOfFin_mem σ.property.2 k
    have hb : b ∈ Y := hm.symm ▸ F.map_mem ha
    have hc : b.card = a.card := by rw [hm, Finset.card_map]
    change (if he : a ∈ X ∧ a.card = n+1 then F.pullback n (u (e 0)).1 ⟨a,he⟩ else 0) =
      (if he : b ∈ Y ∧ b.card = n+1 then (u (e 0)).1 ⟨b,he⟩ else 0)
    by_cases e0 : a.card = n+1
    · rw [dite_eq_left ⟨ha,e0⟩, dite_eq_left ⟨hb,hc.trans e0⟩, OrderedSimplicialMap.pullback_apply]
      exact congrArg (fun τ : Simplex Y n => (u (e 0)).1 τ) (Subtype.ext hm.symm)
    · rw [dite_eq_right (fun t => e0 t.2), dite_eq_right (fun t => e0 (hc.symm.trans t.2))]
  · simp [homogeneous,h]

theorem integral_pullback (ν : EM G (n+1) (p+1) → Q) (a b : Cochain Y n G)
    (σ : Simplex X p) :
    integral X n p ν (F.pullback n a) (F.pullback n b) σ =
      integral Y n p ν a b (F.mapSimplex σ) := by
  let lay (v : Cochain Y n G) (x : V) := (v,x)
  have h := equal_on_walks (π:=Prod.snd)
    ((pullCochain (affineField X n) ν).comp (vertices (left F n)))
    ((pullCochain (affineField Y n) ν).comp (vertices (right F n)))
    (weights F n p ν σ) (segment_walk (a:=lay a) (b:=lay b)
      (fun _ => rfl) (fun _ => rfl) (spatialVertices X p σ))
  simp only [LinearMap.comp_apply,vertices_segment] at h
  unfold integral GeneralSphereT.Transport.Prism.segment
  rw [extend_gen,extend_gen,vertices_map,segment_map]
  exact h

def pullClosed : closed Y G n →+ closed X G n :=
  ((F.pullback n).toAddMonoidHom.comp (closed Y G n).subtype).codRestrict _ fun z => by
    change coboundary X n (F.pullback n z.val) = 0
    rw [← show F.pullback (n+1) (coboundary Y n z.val) =
      coboundary X n (F.pullback n z.val) from LinearMap.congr_fun (F.pullback_coboundary n) z.val,
      show coboundary Y n z.val = 0 from z.property, map_zero]

theorem readout_pullback (ν : EM G (n+1) (p+1) → Q) (v : Cochain Y n G)
    (z : closed Y G n) (σ : Simplex X p) :
    readout X n p ν (F.pullback n v) (pullClosed F n z) σ =
      readout Y n p ν v z (F.mapSimplex σ) := by
  change integral X n p ν (-(F.pullback n v)) (F.pullback n z.val) σ -
    integral X n p ν (-(F.pullback n v)) 0 σ = _
  rw [← map_neg, ← map_zero (F.pullback n), integral_pullback, integral_pullback]
  rfl

end Braiding.Interval.Spatial
