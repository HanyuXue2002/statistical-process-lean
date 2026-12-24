import Braiding.GoodFillingWeak
import Braiding.CoverChains

/-!
# Fillings in the ordinary simplicial chains of a subcomplex cover

For each intersection, the span of all supported weak simplices is
the image of its own chain complex. This uses every simplex, including
degeneracies. The degree-zero condition is the ordinary augmentation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial
open GeneralSphereT.Transport.SpatialPair GeneralSphereT.SimplicialCochain
namespace Braiding

namespace Carried
variable {A B : SSet.{0}}

/-- Reduced exactness on actual chains, in all nonnegative degrees. -/
def Acyclic (A : SSet.{0}) : Prop :=
  ∀ n (z : (C A).X n), Cycle A n z → ∃ w, (C A).d (n+1) n w = z

private theorem degree_zero (A : SSet.{0}) (ha : IsIso (A.homology₀ε Z))
    (z : (C A).X 0) (hz : aug A z = 0) :
    ∃ w, (C A).d 1 0 w = z := by
  let p := SSet.π₀.fromChainComplexXZero A Z
  let f : (∐ (fun _ : SSet.π₀ A => Z)) ⟶ Z := Sigma.desc (fun _ => 𝟙 Z)
  have : IsIso ((A.homology₀Iso Z).hom ≫ f) := ha
  have hf : IsIso f := IsIso.of_isIso_comp_left (A.homology₀Iso Z).hom f
  have hp : p ≫ f = aug A := by
    apply gen_ext
    intro x
    have h : A.ιChainComplex (R:=Z) x ≫ p ≫ f = 𝟙 Z := by
      rw [← Category.assoc,SSet.π₀.comp_fromChainComplexXZero]
      exact Sigma.ι_desc _ _
    rw [aug_gen]
    exact ConcreteCategory.congr_hom h 1
  have h0 : p z = 0 := by
    apply (Preadditive.mono_iff_injective f).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom hp z).trans hz
  let S := ShortComplex.mk ((C A).d 1 0) p (SSet.π₀.d_fromChainComplexXZero A Z 1)
  have he : S.Exact := S.exact_of_g_is_cokernel (A.isColimitCokernelCoforkChainComplexDOneZero Z)
  exact S.moduleCat_exact_iff.mp he z h0

theorem acyclic_of_homology (A : SSet.{0}) (ha : IsIso (A.homology₀ε Z))
    (hp : ∀ n, IsZero (A.homology Z (n+1))) : Acyclic A := by
  intro n z hz
  cases n with
  | zero => exact degree_zero A ha z hz
  | succ n =>
    have h := (exactAt_iff_isZero_homology (C A) (n+1)).mpr (hp n)
    rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)] at h
    exact (ShortComplex.moduleCat_exact_iff _).mp h z hz

theorem augmentation_map (j : A ⟶ B) :
    (SSet.chainComplexMap j Z).f 0 ≫ aug B = aug A := by
  apply gen_ext
  intro x
  change aug B ((SSet.chainComplexMap j Z).f 0 (gen A x)) = _
  rw [map_gen,aug_gen,aug_gen]

theorem map_cycle (j : A ⟶ B) (n : ℕ) (z : (C A).X n) (hz : Cycle A n z) :
    Cycle B n ((SSet.chainComplexMap j Z).f n z) := by
  cases n with
  | zero => exact (ConcreteCategory.congr_hom (augmentation_map j) z).trans hz
  | succ n =>
    have h := ConcreteCategory.congr_hom ((SSet.chainComplexMap j Z).comm (n+1) n) z
    change (C A).d (n+1) n z = 0 at hz
    exact h.trans ((congrArg ((SSet.chainComplexMap j Z).f n) hz).trans (map_zero _))

theorem Acyclic.retract (h : Acyclic B) (j : A ⟶ B) (r : B ⟶ A) (e : j ≫ r = 𝟙 A) :
    Acyclic A := by
  intro n z hz
  have split : (SSet.chainComplexMap j Z).f n ≫ (SSet.chainComplexMap r Z).f n = 𝟙 _ := by
    apply gen_ext
    intro x
    change (SSet.chainComplexMap r Z).f n ((SSet.chainComplexMap j Z).f n (gen A x)) = gen A x
    rw [map_gen,map_gen]
    exact congrArg (gen A) (ConcreteCategory.congr_hom (NatTrans.congr_app e _) x)
  obtain ⟨w,hw⟩ := h n _ (map_cycle j n z hz)
  refine ⟨(SSet.chainComplexMap r Z).f (n+1) w,?_⟩
  exact (ConcreteCategory.congr_hom ((SSet.chainComplexMap r Z).comm (n+1) n) w).trans
    ((congrArg ((SSet.chainComplexMap r Z).f n) hw).trans (ConcreteCategory.congr_hom split z))

theorem injective_f (j : A ⟶ B) (n : ℕ)
    (hi : Function.Injective (j.app (op ⦋n⦌))) :
    Function.Injective ((SSet.chainComplexMap j Z).f n) := by
  let u := Function.extend (j.app (op ⦋n⦌)) (gen A) 0
  let r := desc B (B:=(C A).X n) u
  have e : (SSet.chainComplexMap j Z).f n ≫ r = 𝟙 _ := by
    apply gen_ext
    intro x
    change desc B u ((SSet.chainComplexMap j Z).f n (gen A x)) = gen A x
    rw [map_gen,desc_gen]
    exact hi.extend_apply (gen A) 0 x
  have hr : Function.LeftInverse r ((SSet.chainComplexMap j Z).f n) :=
    fun x => ConcreteCategory.congr_hom e x
  exact hr.injective

theorem gen_mem {n : ℕ} (P : Submodule ℤ ((C A).X n))
    (h : ∀ x, gen A x ∈ P) (z : (C A).X n) : z ∈ P := by
  let U := @ModuleCat.of ℤ _ ((C A).X n ⧸ P) (Submodule.Quotient.addCommGroup P)
    (Submodule.Quotient.module P)
  let u : (C A).X n ⟶ U := ConcreteCategory.ofHom (C := ModuleCat ℤ) P.mkQ
  have hu : u = 0 := by
    apply gen_ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero P).mpr (h x)
  exact (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom hu z)

theorem loc_eq {I : Type} (R : Family B I) (J : Set I) (j : A ⟶ B) (n : ℕ)
    (image : ∀ x : B _⦋n⦌, J ⊆ R.tags x ↔ ∃ y, j.app (op ⦋n⦌) y = x) :
    R.loc J n = LinearMap.range ((SSet.chainComplexMap j Z).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (image x).mp hx
    exact ⟨gen A y,map_gen j y⟩
  · rintro _ ⟨z,rfl⟩
    apply gen_mem ((R.loc J n).comap ((SSet.chainComplexMap j Z).f n).hom) _ z
    intro x
    change (SSet.chainComplexMap j Z).f n (gen A x) ∈ R.loc J n
    rw [map_gen]
    exact Submodule.subset_span ⟨_,(image _).mpr ⟨x,rfl⟩,rfl⟩

theorem local_filling {I : Type} (R : Family B I) (J : Set I) (j : A ⟶ B)
    (hi : ∀ n, Function.Injective (j.app (op ⦋n⦌)))
    (image : ∀ n (x : B _⦋n⦌), J ⊆ R.tags x ↔ ∃ y, j.app (op ⦋n⦌) y = x)
    (ha : Acyclic A) (n : ℕ) (z : (C B).X n) (hs : z ∈ R.loc J n) (hz : Cycle B n z) :
    ∃ w, w ∈ R.loc J (n+1) ∧ (C B).d (n+1) n w = z := by
  rw [loc_eq R J j n (image n)] at hs
  obtain ⟨v,rfl⟩ := hs
  have hv : Cycle A n v := by
    cases n with
    | zero => exact (ConcreteCategory.congr_hom (augmentation_map j) v).symm.trans hz
    | succ n =>
      apply injective_f j n (hi n)
      rw [map_zero]
      exact (ConcreteCategory.congr_hom ((SSet.chainComplexMap j Z).comm (n+1) n) v).symm.trans hz
  obtain ⟨w,hw⟩ := ha n v hv
  refine ⟨(SSet.chainComplexMap j Z).f (n+1) w,?_,?_⟩
  · rw [loc_eq R J j (n+1) (image _)]
    exact ⟨w,rfl⟩
  · exact (ConcreteCategory.congr_hom ((SSet.chainComplexMap j Z).comm (n+1) n) w).trans
      (congrArg ((SSet.chainComplexMap j Z).f n) hw)

end Carried

section Full
open GeneralSphereT.Transport.Prism
variable {V : Type} [LinearOrder V]
local instance coneLE : LE (Option V) := @WithBot.instLE V inferInstance
local instance coneLT : LT (Option V) := @WithBot.instLT V inferInstance
local instance coneOrder : LinearOrder (Option V) := @WithBot.linearOrder V inferInstance

/-- Collapse the new bottom vertex to the least vertex of a full simplex.
The map on weak simplices permits the two initial vertices to coincide. -/
private def collapse (X : AbstractSimplicialComplex V) (full : ∀ s : Finset V, s.Nonempty → s ∈ X)
    (b : V) (hb : ∀ v, b ≤ v) :
    orderedComplexSSet (simplicialCone X) ⟶ orderedComplexSSet X := by
  let f : Option V →o V := {
    toFun := fun x => x.getD b
    monotone' := by
      intro i j h
      cases i with
      | none => exact hb _
      | some u =>
        cases j with
        | none => exact False.elim ((WithBot.not_coe_le_bot (a:=u)) h)
        | some v => exact WithBot.coe_le_coe.mp h }
  exact {
    app := fun Δ => ↾fun x => ⟨f.comp x.val,full _ (Finset.image_nonempty.mpr Finset.univ_nonempty)⟩
    naturality := by intros; ext x; rfl }

private theorem acyclic_full (X : AbstractSimplicialComplex V)
    (full : ∀ s : Finset V, s.Nonempty → s ∈ X) (b : V) (hb : ∀ v, b ≤ v) :
    Carried.Acyclic (orderedComplexSSet X) := by
  have h := Carried.acyclic_of_homology (orderedComplexSSet (simplicialCone X))
    (cone_aug X) (fun n => cone_vanish X (n+1) (by omega))
  refine h.retract (literalConeBottomMap X) (collapse X full b hb) ?_
  ext Δ x
  rfl

end Full

namespace Cover
variable {V I : Type} [LinearOrder V]
variable {X : AbstractSimplicialComplex V} (D : Cover X I)

/-- Tags record all cover members containing a simplex, including
every degenerate simplex on the same vertex support. -/
def carried : Carried.Family (orderedComplexSSet X) I where
  tags x := {i | orderedSimplexSupport x.val ∈ D.faces i}
  cover x := D.covers _ x.property
  face x i := by
    intro j hx
    exact D.down j _ hx _ (orderedSimplexSupport_comp_subset x.val (SimplexCategory.δ i).toOrderHom)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem fills_of_intersections
    (hv : ∀ (J : Set I), J.Nonempty → (D.common J).Nonempty →
      Carried.Acyclic (orderedComplexSSet (D.intersection J))) :
    Carried.Fills D.carried := by
  intro J hJ h0
  let F := D.commonInclusion J hJ
  obtain ⟨x,hx⟩ := h0
  have ne : (D.common J).Nonempty := ⟨orderedSimplexSupport x.val, fun i hi => hx hi⟩
  have hi (k : ℕ) : Function.Injective (F.toSSetMap.app (op ⦋k⦌)) := by
    intro y z e
    apply Subtype.ext
    apply OrderHom.ext
    funext i
    exact F.toOrderEmbedding.injective
      (congrArg (fun a : (orderedComplexSSet X) _⦋k⦌ => a.val i) e)
  refine Carried.local_filling D.carried J F.toSSetMap hi ?_ (hv J hJ ne)
  intro n y
  exact (show J ⊆ D.carried.tags y ↔ orderedSimplexSupport y.val ∈ D.common J from
    ⟨fun h i hi => h hi,fun h i hi => h i hi⟩).trans (D.inclusion_weak J hJ n y)

variable [Fintype V]

theorem fills (hg : D.Good) : Carried.Fills D.carried := by
  apply D.fills_of_intersections
  intro J hJ he
  let := hg J hJ he
  exact Carried.acyclic_of_homology _ (Link.acyclic_aug (D.intersection J))
    (Link.acyclic_positive (D.intersection J))

theorem fills_full (h : ∀ i (s : Finset V), s.Nonempty → D.contains i s → s ∈ D.faces i) :
    Carried.Fills D.carried := by
  apply D.fills_of_intersections
  intro J hJ he
  obtain ⟨σ,hσ⟩ := he
  obtain ⟨v,hv⟩ := (X.isRelLowerSet_faces (D.sub _ σ (hσ _ hJ.choose_spec))).1
  let b : D.CommonVertex J := ⟨v, fun i hi => D.vertices (hσ i hi) v hv⟩
  let all : Finset (D.CommonVertex J) := Finset.univ
  have hn : all.Nonempty := ⟨b,Finset.mem_univ _⟩
  refine acyclic_full (D.intersection J) ?_ (all.min' hn)
    (fun w => Finset.min'_le all w (Finset.mem_univ _))
  intro s hs
  refine ⟨hs,fun i hi => h _ _ hs.map ?_⟩
  intro w hw
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hw
  exact u.property i hi

end Cover
end Braiding
