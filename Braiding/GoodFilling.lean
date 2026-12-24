import Braiding.Transfer
import Braiding.LinkAcyclic
import Braiding.LinkGeometry

/-!
# Integral fillings in contractible intersections

Use the group of ambient integral chains modulo boundaries supported in
the subcomplex as a coefficient group. The quotient map is a cocycle on
the subcomplex. By vanishing of reduced cohomology it annihilates every
supported reduced cycle, which gives a filling with integral coefficients.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Braiding
open GeneralSphereT.SimplicialCochain
open GeneralSphereT.SimplicialCochain.OrderedSimplicialMap

namespace Extension

variable {V W Q : Type} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
variable [AddCommGroup Q] {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable {D : Set (Finset V)} {n : ℕ}

/-- The boundaries in X that admit a filling supported in D. -/
def boundsIn (X : AbstractSimplicialComplex V) (D : Set (Finset V)) (n : ℕ) :
    Submodule ℤ (Chain X n) where
  carrier := {z | ∃ w : Chain X (n+1), Supported D w ∧ boundary X n w = z}
  zero_mem' := ⟨0, fun _ _ => rfl, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨w+v,?_,map_add _ _ _⟩
    intro σ hs
    rw [Finsupp.add_apply,hw σ hs,hv σ hs,add_zero]
  smul_mem' := by
    rintro c _ ⟨w,hw,rfl⟩
    refine ⟨c • w,?_,map_smul _ _ _⟩
    intro σ hs
    rw [Finsupp.smul_apply,hw σ hs,smul_zero]

omit [LinearOrder V] in
private theorem pair_constant (a : Q) (z : Chain X 0) :
    pair (constantCochain X a) z = augmentation X z • a := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,zero_smul]
  | add u v hu hv => rw [map_add,map_add,hu,hv,add_smul]
  | single σ c =>
    rw [pair,augmentation,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    simp

/-- On a contractible subcomplex, every closed cochain annihilates
reduced cycles supported there. -/
theorem pair_zero_of_reduced (F : OrderedSimplicialMap Y X) (b : W)
    (h : ReducedCohomologyZeroAt (G:=Q) Y b n)
    (image : ∀ k (σ : Simplex X k), σ.val ∈ D ↔ ∃ τ, F.mapSimplex τ = σ)
    (u : Cochain X n Q) (hu : coboundary Y n (F.pullback n u) = 0)
    (z : Chain X n) (hs : Supported D z) (hc : ReducedCycle X n z) :
    pair u z = 0 := by
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := Link.constant_of_reduced b h _ hu
    have eq : pair u z = pair (constantCochain X a) z := by
      apply pair_local _ _ hs
      intro σ hσ
      obtain ⟨τ,rfl⟩ := (image 0 σ).mp hσ
      exact DFunLike.congr_fun ha τ
    change augmentation X z = 0 at hc
    rw [eq,pair_constant,hc,zero_smul]
  | succ n =>
    have mem : F.pullback (n+1) u ∈ LinearMap.range (coboundary (G:=Q) Y n) := by
      rw [show LinearMap.range (coboundary (G:=Q) Y n) =
        LinearMap.ker (coboundary (G:=Q) Y (n+1)) from h]
      exact hu
    obtain ⟨g,hg⟩ := mem
    let v := F.extendCochainByZero n g
    have eq : pair u z = pair (coboundary X n v) z := by
      apply pair_local _ _ hs
      intro σ hσ
      obtain ⟨τ,rfl⟩ := (image (n+1) σ).mp hσ
      rw [← pullback_apply, ← pullback_apply F (n+1) (coboundary X n v),
          pullback_coboundary_apply,show F.pullback n v = g from F.pullback_extendCochainByZero n g,hg]
    change boundary X n z = 0 at hc
    rw [eq, ← pair_boundary, hc, map_zero]

/-- Integral acyclicity for any embedded contractible subcomplex, in
the ambient chain coordinates used by the carrier construction. -/
theorem fill_of_reduced (F : OrderedSimplicialMap Y X) (b : W)
    (hr : ∀ (A : Type) [AddCommGroup A], ReducedCohomologyZeroAt (G:=A) Y b n)
    (image : ∀ k (σ : Simplex X k), σ.val ∈ D ↔ ∃ τ, F.mapSimplex τ = σ)
    (z : Chain X n) (hs : Supported D z) (hc : ReducedCycle X n z) :
    ∃ w : Chain X (n+1), Supported D w ∧ boundary X n w = z := by
  let B := boundsIn X D n
  let u : Cochain X n (Chain X n ⧸ B) :=
    Finsupp.equivFunOnFinite.symm (fun σ => B.mkQ (Finsupp.single σ 1))
  have hp : pair u = B.mkQ := by
    apply Finsupp.lhom_ext
    intro σ c
    rw [← Finsupp.smul_single_one, map_smul, map_smul, pair_single]
    rfl
  have hu : coboundary Y n (F.pullback n u) = 0 := by
    apply Finsupp.ext
    intro τ
    rw [← pullback_coboundary_apply, pullback_apply, ← pair_single, ← pair_boundary, hp]
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    refine ⟨_,?_,rfl⟩
    intro σ hσ
    have he : F.mapSimplex τ ≠ σ := fun e => hσ ((image _ _).mpr ⟨τ,e⟩)
    exact Finsupp.single_eq_of_ne (Ne.symm he)
  have hz := pair_zero_of_reduced F b (hr _) image u hu z hs hc
  rw [hp] at hz
  exact (Submodule.Quotient.mk_eq_zero B).mp hz

theorem fill_of_contractible (F : OrderedSimplicialMap Y X) (b : W)
    [ContractibleSpace (SSet.toTop.obj (orderedComplexSSet Y))]
    (image : ∀ k (σ : Simplex X k), σ.val ∈ D ↔ ∃ τ, F.mapSimplex τ = σ)
    (z : Chain X n) (hs : Supported D z) (hc : ReducedCycle X n z) :
    ∃ w : Chain X (n+1), Supported D w ∧ boundary X n w = z :=
  fill_of_reduced F b (fun _ _ => Link.reduced_of_contractible Y b n) image z hs hc

end Extension

namespace Cover
open Extension
variable {V I : Type} [LinearOrder V] [Fintype V]
variable {X : AbstractSimplicialComplex V} (D : Cover X I)

/-- Intersection of members as a family of nonempty faces. -/
def common (J : Set I) : Set (Finset V) := {τ | ∀ i ∈ J, τ ∈ D.faces i}

/-- Only vertices that actually occur in this intersection are retained. -/
abbrev CommonVertex (J : Set I) := {v : V // ({v} : Finset V) ∈ D.common J}

instance commonFintype (J : Set I) : Fintype (D.CommonVertex J) := Fintype.ofFinite _

def intersection (J : Set I) : AbstractSimplicialComplex (D.CommonVertex J) where
  faces := {s | s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ D.common J}
  isRelLowerSet_faces := by
    rintro s ⟨hn,hs⟩
    exact ⟨hn, fun t ht he => ⟨he, fun i hi =>
      D.down i _ (hs i hi) _ (Finset.map_subset_map.mpr ht) he.map⟩⟩
  singleton_mem := by
    intro v
    exact ⟨Finset.singleton_nonempty _, by simpa using v.property⟩

def commonInclusion (J : Set I) (hJ : J.Nonempty) :
    OrderedSimplicialMap (D.intersection J) X where
  toOrderEmbedding := OrderEmbedding.subtype _
  map_mem := fun h => D.sub hJ.choose _ (h.2 _ hJ.choose_spec)

omit [Fintype V] in
theorem inclusion_image (J : Set I) (hJ : J.Nonempty) (k : ℕ) (σ : Simplex X k) :
    σ.val ∈ D.common J ↔ ∃ τ, (D.commonInclusion J hJ).mapSimplex τ = σ := by
  classical
  constructor
  · intro h
    have hv : ∀ v ∈ σ.val, ({v} : Finset V) ∈ D.common J :=
      fun v hm i hi => D.vertices (h i hi) v hm
    let s := σ.val.subtype (fun v => ({v} : Finset V) ∈ D.common J)
    have he : s.map (Function.Embedding.subtype _) = σ.val := Finset.subtype_map_of_mem hv
    have hc : s.card = k+1 :=
      (Finset.card_map _).symm.trans ((congrArg Finset.card he).trans σ.property.2)
    have hs : s ∈ D.intersection J :=
      ⟨Finset.card_pos.mp (by omega),by rw [he]; exact h⟩
    exact ⟨⟨s,hs,hc⟩,Subtype.ext he⟩
  · rintro ⟨τ,rfl⟩
    exact τ.property.1.2

/-- Every nonempty finite intersection of a finite subcomplex cover
has contractible geometric realization. -/
def Good : Prop :=
  ∀ (J : Set I), J.Nonempty → (D.common J).Nonempty →
    ContractibleSpace (SSet.toTop.obj (orderedComplexSSet (D.intersection J)))

theorem fill_common (hg : D.Good) (J : Set I) (hJ : J.Nonempty)
    (n : ℕ) (z : Chain X n) (hs : Supported (D.common J) z) (hc : ReducedCycle X n z) :
    ∃ w : Chain X (n+1), Supported (D.common J) w ∧ boundary X n w = z := by
  by_cases he : (D.common J).Nonempty
  · obtain ⟨σ,hσ⟩ := he
    obtain ⟨v,hv⟩ := (X.isRelLowerSet_faces (D.sub _ σ (hσ _ hJ.choose_spec))).1
    let b : D.CommonVertex J := ⟨v,fun i hi => D.vertices (hσ i hi) v hv⟩
    let := hg J hJ ⟨σ,hσ⟩
    exact fill_of_contractible (D.commonInclusion J hJ) b (D.inclusion_image J hJ) z hs hc
  · refine ⟨0,fun _ _ => rfl,?_⟩
    rw [map_zero]
    exact Finsupp.ext fun σ => (hs σ (fun h => he ⟨_,h⟩)).symm

theorem fill_of_good (hg : D.Good) : D.Fill := by
  intro n τ _ z hs hc
  let J := {i | D.contains i τ.val}
  have hJ : J.Nonempty := τ.property.1.2
  exact D.fill_common hg J hJ n z hs hc

end Cover
end Braiding
