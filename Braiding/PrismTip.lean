import Braiding.PrismHead
import Braiding.TimeDK

/-! The apex and spatial vertices as one ordered word, and the face
coordinates of the classifying simplex of a primitive field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
namespace Braiding.Interval
open CategoryTheory Opposite Simplicial
open GeneralSphereT.SimplicialCochain GeneralSphereT.DoldKanExplicitBridge
open GeneralSphereT.Transport.Prism (classifyingValue affineField stringCochain
  stringCochain_face spatialRead spatialRead_d spatialVertices)

variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable (X : AbstractSimplicialComplex V) (n r : ℕ)

def tip (σ : Simplex X (r+1)) : Fin (r+3) → Fin 1 ⊕ V :=
  Fin.cons (Sum.inl 0) (fun i => Sum.inr (σ.val.orderEmbOfFin σ.property.2 i))

omit [Fintype V] in
theorem tip_list (σ : Simplex X (r+1)) :
    ([0] : List (Fin 1)).map (Sum.inl : Fin 1 → Fin 1 ⊕ V) ++
      (spatialVertices X (r+1) σ).map Sum.inr = List.ofFn (tip X r σ) := by
  rw [List.ofFn_succ (f:=tip X r σ), spatialVertices, List.map_ofFn]
  rfl

def faceDelta (w : Fin (n+2) → Cochain X n G × V) : G :=
  Time.alt fun i : Fin (n+2) => affineField X n (fun j => w (i.succAbove j))

omit [Fintype V] in
theorem classifying_coordinate {p : ℕ} (x : Fin (p+1) → Cochain X n G × V)
    (e : Time.Emb (n+1) p) :
    ((Time.EM.toK G (n+1) p).symm (classifyingValue (affineField X n) x)).z e =
      faceDelta X n (fun j => x (e j)) := by
  let c := stringCochain (affineField X n) x
  let z := standardCoboundaryCocycle p n G c
  have he : (Time.EM.toK G (n+1) p).symm (classifyingValue (affineField X n) x) =
      (Time.EM.toStandard G (n+1) p).symm z := by
    apply (Time.EM.toK G (n+1) p).injective
    rw [Equiv.apply_symm_apply]
    change standardGlobalKEquiv p (n+1) z = standardGlobalKEquiv p (n+1)
      (Time.EM.toStandard G (n+1) p ((Time.EM.toStandard G (n+1) p).symm z))
    rw [Equiv.apply_symm_apply]
  rw [he]
  change cochainFaceEmbeddingLinearEquiv p (n+1) G
    (coboundary (standardSimplex p) n c) e = _
  rw [cochainFaceEmbeddingLinearEquiv_coboundary, orderedCoboundary_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [cochainFaceEmbeddingLinearEquiv_apply]
  exact congrArg (((-1:ℤ)^i.val) • ·)
    (stringCochain_face (affineField X n) x (deleteFaceVertex e i))

omit [Fintype V] in
theorem spatial_negative (v : Cochain X n G) (b : Fin (n+1) → V) :
    spatialRead X n (-v) b = - spatialRead X n v b := by
  classical
  simp only [spatialRead, affineField]
  split <;> simp

omit [Fintype V] in
theorem faceDelta_tip (c : V) (v : Cochain X n G) (b : Fin (n+1) → V) :
    faceDelta X n (Fin.cons (0,c) (fun i => (-v,b i))) = - spatialRead X n v b := by
  let x : Fin (n+2) → Cochain X n G × V := Fin.cons (0,c) (fun i => (-v,b i))
  have hz (i : Fin (n+1)) : affineField X n (fun j => x (i.succ.succAbove j)) = 0 := by
    classical
    simp [affineField, x]
  change faceDelta X n x = _
  rw [faceDelta, Time.alt_succ]
  simp only [Fin.zero_succAbove, hz, Time.alt, smul_zero, Finset.sum_const_zero, sub_zero]
  exact spatial_negative X n v b

theorem faceDelta_bottom (v : Cochain X n G) (σ : Simplex X (r+1))
    (b : Fin (n+2) → V) (hb : Monotone b) (hm : ∀ i, b i ∈ σ.val) :
    faceDelta X n (fun i => (-v,b i)) = - spatialRead X (n+1) (coboundary X n v) b := by
  let w : Fin (n+2) →o V := ⟨b,hb⟩
  have sub : orderedSimplexSupport w ⊆ σ.val := by
    intro y hy
    obtain ⟨i,rfl⟩ := (mem_orderedSimplexSupport w y).mp hy
    exact hm i
  let x : (orderedComplexSSet X) _⦋n+1⦌ :=
    ⟨w, (X.isRelLowerSet_faces σ.property.1).2 sub
      (Finset.image_nonempty.mpr Finset.univ_nonempty)⟩
  have h := (spatialRead_d X n (-v) x).symm
  rw [map_neg, spatial_negative] at h
  exact h

#print axioms classifying_coordinate

end Braiding.Interval
