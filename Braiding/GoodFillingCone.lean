import Braiding.GoodFilling

/-! Integer fillings for subcomplexes coned at any one of their vertices.
The proof is combinatorial and does not require a geometric realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding.Extension
open GeneralSphereT.SimplicialCochain
variable {V : Type} [LinearOrder V] [Fintype V]
variable {X : AbstractSimplicialComplex V} {D : Set (Finset V)}

theorem reduced_of_cone {v : V} (hcone : IsConeAt X v) (n : ℕ)
    (Q : Type) [AddCommGroup Q] : ReducedCohomologyZeroAt (G:=Q) X v n := by
  let η := coneApexSimplex X v
  have hc (j : ℕ) (u : Cochain X j Q) (h : coboundary X j u = 0) :
      closedStarCoboundary X η j (restrictClosedStar X η j u) = 0 := by
    have e := LinearMap.congr_fun (restrictClosedStar_coboundary (G:=Q) X η j) u
    exact e.symm.trans ((congrArg (restrictClosedStar X η (j+1)) h).trans (map_zero _))
  cases n with
  | zero =>
    apply le_antisymm _ bot_le
    intro z h
    let r := restrictClosedStar X η 0 z.val
    let a := closedStarAugmentation X η v (mem_coneApexSimplex X v) r
    have ha : z.val = constantCochain X a := by
      apply restrictClosedStar_apex_injective X hcone 0
      rw [restrictClosedStar_constantCochain]
      have e := closedStar_contraction_zero X η v (mem_coneApexSimplex X v) r
      have hr : closedStarCoboundary X η 0 r = 0 := hc 0 z.val h
      rw [hr,map_zero] at e
      exact sub_eq_zero.mp e.symm
    have h0 : a = 0 := (DFunLike.congr_fun ha (basepointSimplex X v)).symm.trans z.property
    apply (Submodule.mem_bot _).mpr
    apply Subtype.ext
    rw [ha,h0]
    ext
    rfl
  | succ n =>
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      exact coboundary_coboundary X n u
    · intro z h
      let r := restrictClosedStar X η (n+1) z
      let g := coneHomotopy X η v (mem_coneApexSimplex X v) n r
      refine ⟨extendCarrierClosedStar X η n g,?_⟩
      apply restrictClosedStar_apex_injective X hcone (n+1)
      have nat := LinearMap.congr_fun (restrictClosedStar_coboundary (G:=Q) X η n)
        (extendCarrierClosedStar X η n g)
      simp only [LinearMap.comp_apply] at nat
      change restrictClosedStar X η (n+1) _ = _
      rw [nat,restrictClosedStar_extendCarrierClosedStar]
      have e := closedStar_contraction_positive X η v (mem_coneApexSimplex X v) n r
      have hr : closedStarCoboundary X η (n+1) r = 0 := hc (n+1) z h
      rw [hr,map_zero,add_zero] at e
      exact e

theorem fill_of_cone (inside : ∀ σ ∈ D, σ ∈ X)
    (down : ∀ σ ∈ D, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ D)
    (v : V) (apex : ({v} : Finset V) ∈ D) (cone : ∀ σ ∈ D, insert v σ ∈ D)
    (n : ℕ) (z : Chain X n) (hs : Supported D z) (hc : ReducedCycle X n z) :
    ∃ w : Chain X (n+1), Supported D w ∧ boundary X n w = z := by
  classical
  let P := fun u : V => ({u} : Finset V) ∈ D
  let e := OrderEmbedding.subtype P
  let Y : AbstractSimplicialComplex (Subtype P) :=
    { faces := {s | s.map e.toEmbedding ∈ D}
      isRelLowerSet_faces := by
        intro s h
        refine ⟨Finset.map_nonempty.mp (X.isRelLowerSet_faces (inside _ h)).1,?_⟩
        intro t sub hn
        exact down _ h _ (Finset.map_subset_map.mpr sub) hn.map
      singleton_mem := by
        intro u
        change ({u} : Finset (Subtype P)).map e.toEmbedding ∈ D
        rw [Finset.map_singleton]
        exact u.property }
  let F : OrderedSimplicialMap Y X := ⟨e,fun h => inside _ h⟩
  let b : Subtype P := ⟨v,apex⟩
  have coneY : IsConeAt Y b := by
    intro σ
    change (insert b σ.val).map e.toEmbedding ∈ D
    rw [Finset.map_insert]
    exact cone _ σ.property
  have image (k : ℕ) (σ : Simplex X k) : σ.val ∈ D ↔ ∃ τ, F.mapSimplex τ = σ := by
    constructor
    · intro h
      have hv : ∀ u ∈ σ.val, P u :=
        fun u hm => down _ h _ (Finset.singleton_subset_iff.mpr hm) (Finset.singleton_nonempty _)
      let s := σ.val.subtype P
      have he : s.map e.toEmbedding = σ.val := Finset.subtype_map_of_mem hv
      have hk : s.card = k+1 :=
        (Finset.card_map _).symm.trans ((congrArg Finset.card he).trans σ.property.2)
      have hy : s ∈ Y := by
        change s.map e.toEmbedding ∈ D
        rw [he]
        exact h
      exact ⟨⟨s,hy,hk⟩,Subtype.ext he⟩
    · rintro ⟨τ,rfl⟩
      exact τ.property.1
  exact fill_of_reduced F b (reduced_of_cone coneY n) image z hs hc

end Braiding.Extension
