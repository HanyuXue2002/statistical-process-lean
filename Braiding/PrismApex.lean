import Braiding.PrismHead

/-!
# Local comparison between the interval and a cone with one apex

A face containing the first vertex reads the zero primitive at that
vertex. Every other face reads only the vertices of the spatial simplex.
The choice of the spatial vertex for the apex hence has no effect.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain Descent Time.Ladder
open GeneralSphereT.Transport.Prism (EM gen spatialVertices affineField layerOf segment
  cons vertices vertices_gen cons_gen layerLift classifyingValue stringCochain_face
  Stretch extend_gen segment_walk vertices_segment)
open Braiding.Time.View (incidence)

variable {V G Q I : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable (X : AbstractSimplicialComplex V) (n r : ℕ) (ν : EM G (n+1) (r+2) → Q)

def conedString (c : V) (f : I → Cochain X n G) (u : Fin (r+2) → I × V) :
    Fin (r+3) → Cochain X n G × V :=
  Fin.cons (0,c) (fun i => layerLift X n f (u i))

omit [LinearOrder V] [Fintype V] in
theorem conedString_list (c : V) (f : I → Cochain X n G) (u : Fin (r+2) → I × V) :
    List.ofFn (conedString X n r c f u) = (0,c) :: (List.ofFn u).map (layerLift X n f) := by
  rw [List.ofFn_succ, List.map_ofFn]
  rfl

omit [Fintype V] in
theorem conedString_value (c c' : V) (f g : I → Cochain X n G) (u : Fin (r+2) → I × V)
    (s : Finset V) (hu : ∀ i, (u i).2 ∈ s)
    (he : ∀ i (τ : Simplex X n), τ.val ⊆ s → f i τ = g i τ) :
    classifyingValue (affineField X n) (conedString X n r c f u) =
      classifyingValue (affineField X n) (conedString X n r c' g u) := by
  classical
  unfold classifyingValue
  congr 2
  apply Finsupp.ext
  intro t
  obtain ⟨b, rfl⟩ := (GeneralSphereT.DoldKanExplicitBridge.faceEmbeddingEquivSimplex (r+2) n).surjective t
  rw [stringCochain_face, stringCochain_face]
  by_cases hb : b 0 = 0
  · simp [affineField, hb, conedString]
  · have hn (j : Fin (n+1)) : b j ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr hb) (b.monotone (Fin.zero_le _)))
    let k (j : Fin (n+1)) : Fin (r+2) := Fin.predAbove 0 (b j)
    have hk (j) : b j = (k j).succ := (Fin.succ_predAbove_zero (hn j)).symm
    have faces (d : V) (a : I → Cochain X n G) :
        (fun j => conedString X n r d a u (b j)) =
          fun j => (a (u (k j)).1, (u (k j)).2) := by
      funext j
      rw [hk]
      rfl
    rw [faces, faces]
    let F := Finset.univ.image fun j => (u (k j)).2
    have hF : F ⊆ s := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact hu (k j)
    change (if h : F ∈ X ∧ F.card = n+1 then f (u (k 0)).1 ⟨F,h⟩ else 0) =
      (if h : F ∈ X ∧ F.card = n+1 then g (u (k 0)).1 ⟨F,h⟩ else 0)
    split
    · exact he _ _ hF
    · rfl

omit [Fintype V] in
theorem coned_weights {d : ℕ} (σ : Simplex X d) (c c' : V) (f g : I → Cochain X n G)
    (he : ∀ i (τ : Simplex X n), τ.val ⊆ σ.val → f i τ = g i τ)
    (ys : List (I × V)) (hw : Stretch (spatialVertices X d σ) (ys.map Prod.snd)) :
    let χ := pullCochain (affineField X n) ν
    ((χ.comp (cons (0,c))).comp (vertices (layerLift X n f))) (gen ys) =
      ((χ.comp (cons (0,c'))).comp (vertices (layerLift X n g))) (gen ys) := by
  dsimp only [LinearMap.comp_apply]
  rw [vertices_gen, vertices_gen, cons_gen, cons_gen]
  simp only [pullCochain, gen, evaluate_single, one_zsmul]
  by_cases h : ys.length = r+2
  · let u : Fin (r+2) → I × V := fun i => ys.get (i.cast h.symm)
    have hu : List.ofFn u = ys := by
      apply List.ext_getElem
      · simp [h]
      · intro i hi hi'
        rw [List.getElem_ofFn]
        rfl
    rw [← hu, ← conedString_list, ← conedString_list, homogeneous_ofFn, homogeneous_ofFn]
    apply congrArg ν
    refine conedString_value X n r c c' f g u σ.val ?_ he
    intro i
    have mem : (u i).2 ∈ ys.map Prod.snd := by
      rw [← hu, List.map_ofFn]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hw.mem mem)
    rw [← hj]
    exact σ.val.orderEmbOfFin_mem σ.property.2 j
  · simp [homogeneous, h]

omit [Fintype V] in
theorem apex_apply (c : V) (v : Cochain X n G) (σ : Simplex X (r+1)) :
    apex X n r ν c v σ =
      ν (classifyingValue (affineField X n)
        (Fin.cons (0,c) (fun i => (-v,σ.val.orderEmbOfFin σ.property.2 i)))) := by
  rw [apex, vertices_gen, cons_gen, spatialVertices, List.map_ofFn]
  let x : Fin (r+3) → Cochain X n G × V :=
    Fin.cons (0,c) (fun i => (-v,σ.val.orderEmbOfFin σ.property.2 i))
  have e : List.ofFn x = (0,c) :: List.ofFn
      ((layerOf X n (-v)) ∘ (fun i => σ.val.orderEmbOfFin σ.property.2 i)) := by
    rw [List.ofFn_succ]
    rfl
  rw [← e]
  simp only [pullCochain, gen, evaluate_single, one_zsmul, homogeneous_ofFn]
  rfl

omit [Fintype V] in
theorem apex_independent (c c' : V) (v : Cochain X n G) :
    apex X n r ν c v = apex X n r ν c' v := by
  funext σ
  rw [apex_apply, apex_apply]
  exact congrArg ν (conedString_value X n r c c' (fun _ : Unit => -v) (fun _ => -v)
    (fun i => ((), σ.val.orderEmbOfFin σ.property.2 i))
    σ.val (fun i => σ.val.orderEmbOfFin_mem σ.property.2 i) (fun _ _ _ => rfl))

theorem coneIntegral_local (c : V) : Reads (invisible X G n r) (coneIntegral X n r ν c) := by
  intro σ a b h
  have e := (invisible_on_faces X G n r σ a b).mp h
  let f : Bool → Cochain X n G := fun i => if i then 0 else -a
  let g : Bool → Cochain X n G := fun i => if i then 0 else -b
  have he : ∀ i (τ : Simplex X n), τ.val ⊆ σ.val → f i τ = g i τ := by
    intro i τ hτ
    cases i
    · exact congrArg Neg.neg (e τ hτ)
    · rfl
  let χ := pullCochain (affineField X n) ν
  let lift := layerLift (G:=G) (I:=Bool) X n
  let lay (i : Bool) (x : V) := (i,x)
  have hw := equal_on_walks (π:=Prod.snd)
    ((χ.comp (cons (0,c))).comp (vertices (lift f)))
    ((χ.comp (cons (0,c))).comp (vertices (lift g)))
    (coned_weights X n r ν σ c c f g he)
    (segment_walk (a:=lay false) (b:=lay true) (fun _ => rfl) (fun _ => rfl) (spatialVertices X r σ))
  simp only [LinearMap.comp_apply, vertices_segment] at hw
  unfold coneIntegral GeneralSphereT.Transport.Prism.segment
  rw [extend_gen, extend_gen]
  exact hw

/-- The interval flow and the negative apex difference differ by a
normalized local decoration. No normalization of ν is necessary. -/
theorem apex_comparison (hν : ClosedOnEM ν) (c : V) :
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, readout X n (r+1) ν v z +
        (apex X n r ν c (v+z.val) - apex X n r ν c v) =
        incidence X Q r (l v - l (v+z.val)) := by
  let T := coneIntegral X n r ν c
  refine ⟨fun v => T v - T 0, ?_, sub_self _, ?_⟩
  · intro σ a b h
    exact congrArg (· - T 0 σ) (coneIntegral_local X n r ν c σ a b h)
  intro v z
  rw [readout_eq, sub_sub_sub_cancel_right, map_sub]
  calc
    _ = (integral X n (r+1) ν (-(v+z.val)) 0 + apex X n r ν c (v+z.val)) -
        (integral X n (r+1) ν (-v) 0 + apex X n r ν c v) := by abel
    _ = _ := by
      rw [apex_stokes X n r ν hν, apex_stokes X n r ν hν]
      dsimp only [T]
      abel

#print axioms apex_comparison
#print axioms apex_independent

end Braiding.Interval
