import Braiding.GoodFilling

/-! The actual intersection includes precisely those weak simplices
whose supports lie in all the specified regions. Repeated vertices are
allowed, so this statement applies directly to unnormalized chains. -/
noncomputable section
open CategoryTheory Opposite Simplicial
open GeneralSphereT.SimplicialCochain
namespace Braiding.Cover
variable {V I : Type} [LinearOrder V]
variable {X : AbstractSimplicialComplex V} (D : Cover X I)

theorem inclusion_weak (J : Set I) (hJ : J.Nonempty) (k : ℕ)
    (x : (orderedComplexSSet X).obj (op ⦋k⦌)) :
    orderedSimplexSupport x.val ∈ D.common J ↔
      ∃ y, (D.commonInclusion J hJ).toSSetMap.app (op ⦋k⦌) y = x := by
  let F := D.commonInclusion J hJ
  constructor
  · intro hx
    let f : Fin (k+1) →o D.CommonVertex J :=
      ⟨fun j => ⟨x.val j, fun i hi => D.vertices (hx i hi) _
        ((mem_orderedSimplexSupport x.val _).mpr ⟨j,rfl⟩)⟩,
        fun _ _ h => x.val.monotone h⟩
    have image : (orderedSimplexSupport f).map F.toOrderEmbedding.toEmbedding =
        orderedSimplexSupport x.val := by
      rw [← orderedSimplexSupport_postcomp_embedding]
      rfl
    have hs : orderedSimplexSupport f ∈ D.intersection J := by
      refine ⟨Finset.image_nonempty.mpr Finset.univ_nonempty,?_⟩
      change (orderedSimplexSupport f).map F.toOrderEmbedding.toEmbedding ∈ D.common J
      rw [image]
      exact hx
    exact ⟨⟨f,hs⟩,Subtype.ext rfl⟩
  · rintro ⟨y,rfl⟩
    rw [OrderedSimplicialMap.toSSetMap_app_coe,orderedSimplexSupport_postcomp_embedding]
    exact y.property.2

end Braiding.Cover
