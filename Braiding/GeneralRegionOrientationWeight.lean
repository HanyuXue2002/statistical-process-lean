import Formalization.Transport.TriangulatedSphere
import Formalization.Section4CochainExtensionByZero

/-! Extension by zero of a signed fundamental chain along an ordered
inclusion. The ambient complexes may have different vertex types. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory Opposite Simplicial AlgebraicTopology HomologicalComplex OpenDisk
namespace Braiding.RegionOrientation
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism GeneralSphereT.Transport.RelativeChains

variable {V W : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable (F : OrderedSimplicialMap X Y) (d : ℕ) (coeff : Simplex X d → ℤ)

def weight (τ : Simplex Y d) : ℤ := by
  classical
  exact if h : ∃ σ : Simplex X d, F.mapSimplex σ = τ then coeff h.choose else 0

omit [Fintype W] in
theorem weight_inside (σ : Simplex X d) :
    weight F d coeff (F.mapSimplex σ) = coeff σ := by
  unfold weight
  split
  · next h => exact congrArg coeff (F.mapSimplex_injective d h.choose_spec)
  · next h => exact (h ⟨σ,rfl⟩).elim

omit [Fintype W] in
theorem weight_outside (τ : Simplex Y d) (h : ¬ ∃ σ : Simplex X d, F.mapSimplex σ = τ) :
    weight F d coeff τ = 0 := by
  unfold weight
  rw [dite_eq_right h]

omit [Fintype V] [Fintype W] in
theorem sorted (σ : Simplex X d) :
    (fun i => F (σ.val.orderEmbOfFin σ.property.2 i)) =
      (F.mapSimplex σ).val.orderEmbOfFin (F.mapSimplex σ).property.2 := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    exact Finset.mem_map.mpr ⟨_,σ.val.orderEmbOfFin_mem σ.property.2 i,rfl⟩
  · exact F.toOrderEmbedding.strictMono.comp (σ.val.orderEmbOfFin σ.property.2).strictMono

local instance allSimplex {T : Type} [Fintype T]
    (K : AbstractSimplicialComplex T) (k : ℕ) : Fintype (Simplex K k) := Fintype.ofFinite _

theorem sum_weight {M : Type} [AddCommGroup M] (g : Simplex Y d → M) :
    (∑ τ : Simplex Y d, weight F d coeff τ • g τ) =
      ∑ σ : Simplex X d, coeff σ • g (F.mapSimplex σ) := by
  symm
  refine Finset.sum_of_injOn (F.mapSimplex (n:=d)) (F.mapSimplex_injective d).injOn
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro τ _ hout
    have hn : ¬ ∃ σ : Simplex X d, F.mapSimplex σ = τ := by
      rintro ⟨σ,rfl⟩
      exact hout ⟨σ,Finset.mem_univ _,rfl⟩
    rw [weight_outside F d coeff τ hn,zero_smul]
  · intro σ _
    rw [weight_inside]

theorem push :
    orientedFacets Y d (weight F d coeff) = vertices F (orientedFacets X d coeff) := by
  unfold orientedFacets
  rw [sum_weight,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul,vertices_gen,List.map_ofFn]
  exact congrArg (fun f => coeff σ • Prism.gen (List.ofFn f)) (sorted F d σ).symm

theorem cycle (hz : boundary (orientedFacets X d coeff) = 0) :
    boundary (orientedFacets Y d (weight F d coeff)) = 0 := by
  rw [push,boundary_vertices,hz,map_zero]

end Braiding.RegionOrientation
