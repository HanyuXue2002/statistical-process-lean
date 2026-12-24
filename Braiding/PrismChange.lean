import Braiding.PrismInterval
import Braiding.TimeNormalize

/-! Additivity and the effect of a cohomological change on the signed
interval integral. The change of the flow is a local decoration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory Opposite Simplicial
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain GeneralSphereT.StandardModels
open GeneralSphereT.Transport.Prism (Chains gen boundary boundary_gen faces faces_ofFn
  EM classifyingValue_face affineField layerOf segment spatialVertices boundary_segment)
open Braiding.Time.View (incidence)
open Braiding.Time.DK (diff)
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable (X : AbstractSimplicialComplex V) (n r : ℕ)

section Cochain
variable {Y : Type*} {q p : ℕ}

theorem pullCochain_add (field : (Fin (q+1) → Y) → G) (u v : EM G (q+1) p → Q) :
    pullCochain field (u+v) = pullCochain field u + pullCochain field v := by
  apply Finsupp.lhom_ext'
  intro xs
  apply LinearMap.ext_ring
  change pullCochain field (u+v) (gen xs) = pullCochain field u (gen xs) + pullCochain field v (gen xs)
  simp only [pullCochain, gen, evaluate_single, one_zsmul, homogeneous]
  split <;> simp

omit [Fintype V] in
theorem integral_add (u v : EM G (n+1) (r+1) → Q) (a b : Cochain X n G) :
    integral X n r (u+v) a b = integral X n r u a b + integral X n r v a b := by
  funext σ
  simp only [integral, pullCochain_add, LinearMap.add_apply, Pi.add_apply]

private theorem diff_apply (θ : EM G (q+1) p → Q) (x : EM G (q+1) (p+1)) :
    diff (K (AddCommGrpCat.of G) (q+1)) Q p θ x =
      ∑ i : Fin (p+2), ((-1:ℤ)^i.val) • θ ((K (AddCommGrpCat.of G) (q+1)).δ i x) := rfl

-- The calculation on generators is adapted from PrismCoboundary.
theorem pullCochain_d (field : (Fin (q+1) → Y) → G) (θ : EM G (q+1) p → Q) :
    pullCochain field (diff (K (AddCommGrpCat.of G) (q+1)) Q p θ) = (pullCochain field θ).comp boundary := by
  have each (k : ℕ) (x : Fin (k+1) → Y) :
      pullCochain field (diff (K (AddCommGrpCat.of G) (q+1)) Q p θ) (gen (List.ofFn x)) =
        pullCochain field θ (boundary (gen (List.ofFn x))) := by
    rw [boundary_gen,faces_ofFn,map_sum]
    by_cases h : k = p+1
    · subst k
      simp only [pullCochain,gen, diff_apply, map_smul,evaluate_single,one_zsmul,homogeneous_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun a => ((-1:ℤ)^i.val) • θ a) (classifyingValue_face field x (Fin.succAboveOrderEmb i))
    · have h' : k+1 ≠ p+2 := by omega
      simp only [pullCochain,gen,map_smul,evaluate_single,homogeneous_ofFn_other _ _ h',
        homogeneous_ofFn_other _ _ h,smul_zero,Finset.sum_const_zero]
  apply Finsupp.lhom_ext'
  intro xs
  apply LinearMap.ext_ring
  change pullCochain field (diff (K (AddCommGrpCat.of G) (q+1)) Q p θ) (gen xs) = pullCochain field θ (boundary (gen xs))
  cases xs with
  | nil => rw [boundary_gen]; simp [pullCochain,homogeneous,faces,gen]
  | cons y ys => simpa only [List.ofFn_get] using each ys.length (y::ys).get

end Cochain

/-- Stokes for a coboundary, including the contribution of the spatial boundary. -/
theorem integral_d (θ : EM G (n+1) (r+1) → Q) (a b : Cochain X n G) :
    integral X n (r+1) (diff (K (AddCommGrpCat.of G) (n+1)) Q (r+1) θ) a b =
      endpoint X n r θ b - endpoint X n r θ a -
        incidence X Q r (integral X n r θ a b) := by
  funext σ
  have h := incidence_boundary X r ((pullCochain (affineField X n) θ).comp
    (segment (layerOf X n a) (layerOf X n b))) σ
  change incidence X Q r (integral X n r θ a b) σ = _ at h
  rw [Pi.sub_apply, Pi.sub_apply, h, integral, pullCochain_d, LinearMap.comp_apply,
    boundary_segment, map_sub, map_sub]
  rfl

/-- The difference of two interval integrals of a coboundary is the
decoration with parameter function v ↦ integral θ (−v) 0. -/
theorem decoration (θ : EM G (n+1) (r+1) → Q) (v z : Cochain X n G)
    (hz : coboundary X n z = 0) :
    integral X n (r+1) (diff (K (AddCommGrpCat.of G) (n+1)) Q (r+1) θ) (-(v+z)) 0 -
      integral X n (r+1) (diff (K (AddCommGrpCat.of G) (n+1)) Q (r+1) θ) (-v) 0 =
      incidence X Q r (integral X n r θ (-v) 0 - integral X n r θ (-(v+z)) 0) := by
  have hz' : coboundary X n (-z) = 0 := by rw [map_neg, hz, neg_zero]
  have he : endpoint X n r θ (-(v+z)) = endpoint X n r θ (-v) := by
    rw [show -(v+z) = -v + -z by abel]
    exact funext (endpoint_closed_shift X n r θ (-v) (-z) hz')
  rw [integral_d, integral_d, he, map_sub]
  abel

#print axioms integral_add
#print axioms decoration

end Braiding.Interval
