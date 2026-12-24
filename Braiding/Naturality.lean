import Formalization.Transport.PrismLocality

/-!
# Naturality of the physical prism under enlargement of a complex

Both complexes are on the same ordered set of vertices. The proof uses the
actual affine field and simplicial Dold--Kan cochain in statistical-process-lean.
No closedness or normalization of ω is required for the restriction identity.
-/

noncomputable section
open CategoryTheory Opposite Simplicial
set_option maxHeartbeats 900000
namespace GeneralSphereT.Transport.Prism.Naturality
open OpenDisk.PhaseDuality GeneralSphereT.SimplicialCochain

variable {G V : Type} [AddCommGroup G] [LinearOrder V] [Fintype V]
  {X Y : AbstractSimplicialComplex V} (h : X ≤ Y) {q d : ℕ}

omit [LinearOrder V] [Fintype V] in
def embed {X Y : AbstractSimplicialComplex V} (h : X ≤ Y) {k : ℕ}
    (σ : Simplex X k) : Simplex Y k := ⟨σ.val, h σ.property.1, σ.property.2⟩

omit [LinearOrder V] [Fintype V] in
theorem embed_injective (k : ℕ) : Function.Injective (embed h (k:=k)) :=
  fun _ _ e => Subtype.ext (congrArg (fun t : Simplex Y k => t.val) e)

/-- The zero extension of an oriented chain does not change its vertex strings. -/
theorem orientedFacets_eq (coeff : Simplex X d → ℤ) (coeff' : Simplex Y d → ℤ)
    (inside : ∀ σ, coeff' (embed h σ) = coeff σ)
    (outside : ∀ σ : Simplex Y d, σ.val ∉ X → coeff' σ = 0) :
    orientedFacets Y d coeff' = orientedFacets X d coeff := by
  classical
  letI : Fintype (Simplex X d) := Fintype.ofFinite _
  letI : Fintype (Simplex Y d) := Fintype.ofFinite _
  unfold orientedFacets
  symm
  refine Finset.sum_of_injOn (embed h) (embed_injective h d).injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro τ _ hout
    have hn : τ.val ∉ X := by
      intro hx
      exact hout ⟨⟨τ.val, hx, τ.property.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [outside τ hn, zero_smul]
  · intro σ _
    rw [inside]
    rfl

theorem boundary_zero (coeff : Simplex X d → ℤ) (coeff' : Simplex Y d → ℤ)
    (inside : ∀ σ, coeff' (embed h σ) = coeff σ)
    (outside : ∀ σ : Simplex Y d, σ.val ∉ X → coeff' σ = 0)
    (hz : boundary (orientedFacets X d coeff) = 0) :
    boundary (orientedFacets Y d coeff') = 0 := by
  rwa [orientedFacets_eq h coeff coeff' inside outside]

/-- Restrict the chosen primitive rather than asking for compatible choices. -/
def res {k : ℕ} (v : Cochain Y k G) : Cochain X k G := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun σ => v (embed h σ)

omit [LinearOrder V] in
theorem res_apply {k : ℕ} (v : Cochain Y k G) (σ : Simplex X k) :
    res h v σ = v (embed h σ) := rfl

theorem res_coboundary (v : Cochain Y q G) :
    coboundary X q (res h v) = res h (coboundary Y q v) := by
  apply Finsupp.ext
  intro σ
  rfl

/-- Compare all the affine weights occurring on walks over a single X-facet.
The ambient complex Y never contributes a new face to such a walk. -/
theorem weight {I : Type*} {p : ℕ} (ω : EM G (q+1) p → Phase) (σ : Simplex X d)
    (f : I → Cochain Y q G) (g : I → Cochain X q G)
    (eq : ∀ i τ, f i (embed h τ) = g i τ)
    (ys : List (I × V)) (hw : Stretch (spatialVertices X d σ) (ys.map Prod.snd)) :
    ((pullCochain (affineField Y q) ω).comp (vertices (layerLift Y q f))) (gen ys) =
    ((pullCochain (affineField X q) ω).comp (vertices (layerLift X q g))) (gen ys) := by
  classical
  simp only [LinearMap.comp_apply]
  rw [vertices_gen,vertices_gen]
  simp only [pullCochain,gen,evaluate_single,one_zsmul]
  by_cases hy : ys.length=p+1
  · let arr : Fin (p+1) → I × V := fun i => ys.get (i.cast hy.symm)
    have ha : List.ofFn arr = ys := by
      apply List.ext_getElem
      · simp [hy]
      · intro i hi hi'
        rw [List.getElem_ofFn]
        rfl
    rw [← ha, List.map_ofFn, List.map_ofFn, homogeneous_ofFn, homogeneous_ofFn]
    apply congrArg ω
    unfold classifyingValue
    congr 2
    apply Finsupp.ext
    intro s
    obtain ⟨b,rfl⟩ := (DoldKanExplicitBridge.faceEmbeddingEquivSimplex p q).surjective s
    rw [stringCochain_face, stringCochain_face]
    let faces := Finset.univ.image (fun j => (arr (b j)).2)
    have sub : faces ⊆ σ.val := by
      intro y hy'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy'
      have mem : (arr (b j)).2 ∈ ys.map Prod.snd := by
        rw [← ha,List.map_ofFn]
        exact List.mem_ofFn.mpr ⟨b j,rfl⟩
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp (hw.mem mem)
      rw [← hk]
      exact σ.val.orderEmbOfFin_mem σ.property.2 k
    have hx : faces ∈ X := (X.isRelLowerSet_faces σ.property.1).2 sub
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    change (if he : faces ∈ Y ∧ faces.card=q+1 then f (arr (b 0)).1 ⟨faces,he⟩ else 0) =
      (if he : faces ∈ X ∧ faces.card=q+1 then g (arr (b 0)).1 ⟨faces,he⟩ else 0)
    by_cases hn : faces.card=q+1
    · rw [dif_pos ⟨h hx,hn⟩, dif_pos ⟨hx,hn⟩]
      exact eq _ ⟨faces,hx,hn⟩
    · rw [dif_neg (fun z => hn z.2), dif_neg (fun z => hn z.2)]
  · simp [homogeneous,hy]

theorem facet {p : ℕ} (ω : EM G (q+1) p → Phase) (σ : Simplex X d)
    (f : Fin 3 → Cochain Y q G) (g : Fin 3 → Cochain X q G)
    (eq : ∀ i τ, f i (embed h τ) = g i τ) :
    facetValue Y q d ω (embed h σ) (f 0) (f 1) (f 2) =
      facetValue X q d ω σ (g 0) (g 1) (g 2) := by
  let lay (i : Fin 3) (x : V) := (i,x)
  have e := equal_on_walks (π:=Prod.snd)
    ((pullCochain (affineField Y q) ω).comp (vertices (layerLift Y q f)))
    ((pullCochain (affineField X q) ω).comp (vertices (layerLift X q g)))
    (weight h ω σ f g eq)
    (triangle_walk (a:=lay 0) (b:=lay 1) (c:=lay 2) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (spatialVertices X d σ))
  simp only [LinearMap.comp_apply,vertices_triangle] at e
  exact congrArg Neg.neg e

theorem affine_eq (ω : EM G (q+1) (d+2) → Phase)
    (coeff : Simplex X d → ℤ) (coeff' : Simplex Y d → ℤ)
    (inside : ∀ σ, coeff' (embed h σ) = coeff σ)
    (outside : ∀ σ : Simplex Y d, σ.val ∉ X → coeff' σ = 0)
    (t s v : Cochain Y q G) (t' s' v' : Cochain X q G)
    (ht : ∀ σ, t (embed h σ) = t' σ)
    (hs : ∀ σ, s (embed h σ) = s' σ)
    (hv : ∀ σ, v (embed h σ) = v' σ) :
    affineMultiplier Y q d ω (orientedFacets Y d coeff') t s v =
      affineMultiplier X q d ω (orientedFacets X d coeff) t' s' v' := by
  rw [orientedFacets_eq h coeff coeff' inside outside]
  unfold affineMultiplier orientedFacets
  simp only [map_sum, map_smul]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro σ _
  simp only [triangle,extend_gen]
  apply congrArg (coeff σ • ·)
  have ef := facet h ω σ ![v,v+s,v+s+t] ![v',v'+s',v'+s'+t'] (by
    intro i τ
    fin_cases i
    · exact hv τ
    · change (v+s) (embed h τ) = (v'+s') τ
      simp only [Finsupp.add_apply, hv, hs]
    · change (v+s+t) (embed h τ) = (v'+s'+t') τ
      simp only [Finsupp.add_apply, hv, hs, ht])
  exact neg_injective ef

/-- Enlarging the complex and extending the oriented chain by zero leaves the
physical prism unchanged on all matching inputs, with arbitrary choices of
representatives of the two exact backgrounds. -/
theorem physicalPrism_eq (ω : EM G (q+1) (d+2) → Phase)
    (coeff : Simplex X d → ℤ) (coeff' : Simplex Y d → ℤ)
    (inside : ∀ σ, coeff' (embed h σ) = coeff σ)
    (outside : ∀ σ : Simplex Y d, σ.val ∉ X → coeff' σ = 0)
    (t s : Cochain Y q G) (a : LinearMap.range (coboundary (G:=G) Y q))
    (t' s' : Cochain X q G) (a' : LinearMap.range (coboundary (G:=G) X q))
    (ht : ∀ σ, t (embed h σ) = t' σ)
    (hs : ∀ σ, s (embed h σ) = s' σ)
    (ha : ∀ σ, a.val (embed h σ) = a'.val σ) :
    physicalPrism Y q d ω coeff' t s a = physicalPrism X q d ω coeff t' s' a' := by
  obtain ⟨v,rfl⟩ := facetCoboundary_surjective Y q a
  have ea : coboundaryToRange X q (res h v) = a' := by
    apply Subtype.ext
    change coboundary X q (res h v) = a'.val
    rw [res_coboundary]
    exact Finsupp.ext ha
  rw [← ea, physicalPrism_on_primitive, physicalPrism_on_primitive]
  exact affine_eq h ω coeff coeff' inside outside t s v t' s' _ ht hs (fun _ => rfl)

end GeneralSphereT.Transport.Prism.Naturality

#print axioms GeneralSphereT.Transport.Prism.Naturality.physicalPrism_eq
#print axioms GeneralSphereT.Transport.Prism.Naturality.boundary_zero
