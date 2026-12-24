import Braiding.TimeEM
import Formalization.Transport.AffineField

/-! The face coordinates of the time cocycle model agree in every degree
with the genuine Dold–Kan sphere, by evaluation on the standard simplex. -/

noncomputable section
open CategoryTheory Opposite Simplicial
open GeneralSphereT.DoldKanExplicitBridge GeneralSphereT.SimplicialCochain
open GeneralSphereT.StandardModels GeneralSphereT.Transport.Prism

namespace Braiding.Time.EM

/-- Reindex the increasing face coordinates by spatial simplices. -/
def toStandard (G : Type) [AddCommGroup G] (q s : ℕ) :
    EM G q s ≃ StandardCocycle s q G where
  toFun x := ⟨(cochainFaceEmbeddingLinearEquiv s q G).symm x.z, by
    apply LinearMap.mem_ker.mpr
    apply (cochainFaceEmbeddingLinearEquiv s (q+1) G).injective
    rw [cochainFaceEmbeddingLinearEquiv_coboundary, LinearEquiv.apply_symm_apply, map_zero]
    exact funext x.closed⟩
  invFun z := ⟨cochainFaceEmbeddingLinearEquiv s q G z.val, by
    intro e
    have h := cochainFaceEmbeddingLinearEquiv_coboundary s q G z.val
    rw [LinearMap.mem_ker.mp z.property, map_zero] at h
    exact congrFun h.symm e⟩
  left_inv x := by
    apply based_ext
    intro e
    exact congrFun ((cochainFaceEmbeddingLinearEquiv s q G).apply_symm_apply x.z) e.val
  right_inv z := Subtype.ext ((cochainFaceEmbeddingLinearEquiv s q G).symm_apply_apply z.val)

variable {G : Type} [AddCommGroup G] {q s t : ℕ}

theorem toStandard_apply (x : EM G q s) (e : Emb q s) :
    (toStandard G q s x).val (faceEmbeddingEquivSimplex s q e) = x.z e :=
  congrFun ((cochainFaceEmbeddingLinearEquiv s q G).apply_symm_apply x.z) e

theorem toStandard_restrict (x : EM G q s) (u : Emb t s) :
    (toStandard G q t (x.restrict u)).val =
      (faceInclusion u).pullback q (toStandard G q s x).val := by
  apply Finsupp.ext
  intro σ
  obtain ⟨e,rfl⟩ := (faceEmbeddingEquivSimplex t q).surjective σ
  rw [OrderedSimplicialMap.pullback_apply, map_face, toStandard_apply, toStandard_apply]
  rfl

/-- Identify the time cocycle model with the Dold–Kan sphere. -/
def toK (G : Type) [AddCommGroup G] (q s : ℕ) :
    EM G q s ≃ (K (AddCommGrpCat.of G) q).obj (op ⦋s⦌) :=
  (toStandard G q s).trans (standardGlobalKEquiv (G := G) s q).toEquiv

theorem toK_apply (x : EM G q s) :
    toK G q s x = standardGlobalKEquiv s q (toStandard G q s x) := rfl

set_option maxHeartbeats 1500000 in
private theorem pullback_eq (u : Emb t s) (z : StandardCocycle s q G)
    (hp : (faceInclusion u).pullback q z.val ∈ StandardCocycle t q G) :
    standardGlobalKEquiv t q (⟨_, hp⟩ : StandardCocycle t q G) =
      (cocycleToKMap (standardSimplex s) q z.val (LinearMap.mem_ker.mp z.property)).app
        (op ⦋t⦌) ((faceInclusion u).toSSetMap.app (op ⦋t⦌) (standardSimplexTop t)) := by
  rw [standardGlobalKEquiv_apply]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (cocycleToKMap_pullback (faceInclusion u) q z.val
      (LinearMap.mem_ker.mp z.property)) (op ⦋t⦌)) (standardSimplexTop t)
  exact h.symm

set_option maxHeartbeats 3000000 in
private theorem natural_eq (θ : ⦋t⦌ ⟶ ⦋s⦌) (z : StandardCocycle s q G) :
    (cocycleToKMap (standardSimplex s) q z.val (LinearMap.mem_ker.mp z.property)).app
      (op ⦋t⦌) ((orderedComplexSSet (standardSimplex s)).map θ.op (standardSimplexTop s)) =
    (K (AddCommGrpCat.of G) q).map θ.op (standardGlobalKEquiv s q z) := by
  rw [standardGlobalKEquiv_apply]
  exact underlyingSSetMap_naturality_apply
    (X := orderedComplexSSet (standardSimplex s)) (A := K (AddCommGrpCat.of G) q)
    (cocycleToKMap (standardSimplex s) q z.val (LinearMap.mem_ker.mp z.property))
    θ.op (standardSimplexTop s)

set_option maxHeartbeats 1500000 in
/-- Naturality for every strictly increasing vertex map. -/
theorem toK_restrict (x : EM G q s) (u : Emb t s) :
    toK G q t (x.restrict u) =
      (K (AddCommGrpCat.of G) q).map
        (show ⦋t⦌ ⟶ ⦋s⦌ from SimplexCategory.Hom.mk u.toOrderHom).op (toK G q s x) := by
  let F := faceInclusion u
  let θ : ⦋t⦌ ⟶ ⦋s⦌ := SimplexCategory.Hom.mk u.toOrderHom
  let z := toStandard G q s x
  have hp : F.pullback q z.val ∈ StandardCocycle t q G := by
    rw [show F.pullback q z.val = _ from (toStandard_restrict x u).symm]
    exact (toStandard G q t (x.restrict u)).property
  let w : StandardCocycle t q G := ⟨_,hp⟩
  have hw : toStandard G q t (x.restrict u) = w := Subtype.ext (toStandard_restrict x u)
  have top : F.toSSetMap.app (op ⦋t⦌) (standardSimplexTop t) =
      (orderedComplexSSet (standardSimplex s)).map θ.op (standardSimplexTop s) := by
    apply Subtype.ext
    ext i
    rfl
  rw [toK_apply, toK_apply, hw]
  refine (pullback_eq u z hp).trans ?_
  rw [top]
  exact natural_eq θ z

theorem toK_face (x : EM G q (s+1)) (i : Fin (s+2)) :
    toK G q s (x.face i) =
      (K (AddCommGrpCat.of G) q).map (SimplexCategory.δ i).op (toK G q (s+1) x) :=
  toK_restrict x (del i)

end Braiding.Time.EM
