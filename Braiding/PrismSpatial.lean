import Braiding.PrismSpatialIntegral
import Braiding.PrismIdentification
import Formalization.Section4CochainExtensionByZero
import Mathlib.Data.Finset.Preimage

/-! Pullback of an arbitrary local flow. Both inputs can be extended
along an ordered embedding because closed cochains on the source in the
specified range are constant or exact. Locality makes the answer independent
of both extensions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval.Spatial
open GeneralSphereT.SimplicialCochain Braiding.Time.Ladder Braiding.Link Braiding.Descent
open Braiding.Time.View (incidence asFun)
section Restrictions
variable {V W G Q : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  [AddCommGroup G] [AddCommGroup Q] {X : AbstractSimplicialComplex V}
  {Y : AbstractSimplicialComplex W} (F : OrderedSimplicialMap X Y) {n p d : ℕ}
  (h : ReducedLinks X G d) (k : ReducedLinks Y G d) (hn : n < d)

theorem cochains_surjective (n : ℕ) : Function.Surjective (F.pullback (G:=G) n) :=
  fun v => ⟨F.extendCochainByZero n v, F.pullback_extendCochainByZero n v⟩

include h hn in
theorem closed_surjective : Function.Surjective (pullClosed (G:=G) F n) := by
  intro z
  cases n with
  | zero =>
    obtain ⟨a,ha⟩ := constants_of_links (vanishing_of_reduced h) hn z.val z.property
    refine ⟨⟨constantCochain Y a,coboundary_constantCochain Y a⟩,Subtype.ext ?_⟩
    exact (show F.pullback 0 (constantCochain Y a) = constantCochain X a from
      Finsupp.ext fun _ => rfl).trans ha
  | succ m =>
    obtain ⟨u,_,hu⟩ := supported_exact_of_links d (vanishing_of_reduced h) hn
      ∅ m (Nat.lt_succ_self _) z.val (by simp) z.property
    obtain ⟨v,rfl⟩ := cochains_surjective F m u
    refine ⟨⟨coboundary Y m v, coboundary_coboundary Y m v⟩,Subtype.ext ?_⟩
    exact (show F.pullback (m+1) (coboundary Y m v) = coboundary X m (F.pullback m v)
      from LinearMap.congr_fun (F.pullback_coboundary m) v).trans hu

theorem invisible_image (σ : Simplex X p) (a b : Cochain Y n G)
    (hab : F.pullback n a - F.pullback n b ∈ invisible X G n p σ) :
    a-b ∈ invisible Y G n p (F.mapSimplex σ) := by
  apply (invisible_on_faces Y G n p _ _ _).mpr
  intro τ hτ
  obtain ⟨s,hs,he⟩ := Finset.subset_map_iff.mp hτ
  have hc : s.card = n+1 := by rw [← Finset.card_map (f:=F.toOrderEmbedding.toEmbedding),
    ← he, τ.property.2]
  have hm := (X.isRelLowerSet_faces σ.property.1).2 hs
    (Finset.card_pos.mp (show 0 < s.card by omega))
  let t : Simplex X n := ⟨s,hm,hc⟩
  have ht : τ = F.mapSimplex t := Subtype.ext he
  rw [ht]
  exact (invisible_on_faces X G n p _ _ _).mp hab t hs

theorem incidence_pullback (f : Simplex Y p → Q) :
    incidence X Q p (fun σ => f (F.mapSimplex σ)) =
      fun σ => incidence Y Q p f (F.mapSimplex σ) := by
  have e : (asFun X Q p).symm (fun σ => f (F.mapSimplex σ)) =
      F.pullback p ((asFun Y Q p).symm f) := Finsupp.ext fun _ => rfl
  funext σ
  change coboundary X p ((asFun X Q p).symm (fun τ => f (F.mapSimplex τ))) σ = _
  rw [e, ← F.pullback_coboundary_apply]
  rfl

def liftClosed (z : closed X G n) := (closed_surjective F h hn z).choose

theorem liftClosed_spec (z : closed X G n) :
    F.pullback n (liftClosed F h hn z).val = z.val :=
  congrArg Subtype.val (closed_surjective F h hn z).choose_spec

def table (j : (chart Q k hn).flows p) (v : Cochain X n G) (z : closed X G n)
    (σ : Simplex X p) : Q :=
  j.val (F.extendCochainByZero n v) (liftClosed F h hn z) (F.mapSimplex σ)

theorem table_pullback (j : (chart Q k hn).flows p)
    (v : Cochain Y n G) (z : closed Y G n) :
    table F h k hn j (F.pullback n v) (pullClosed F n z) =
      fun σ => j.val v z (F.mapSimplex σ) := by
  funext σ
  apply ((solutions k hn _ _).mp j.property).1
  · apply invisible_image F σ
    rw [F.pullback_extendCochainByZero, sub_self]
    exact AddSubgroup.zero_mem _
  · apply invisible_image F σ
    rw [liftClosed_spec]
    change F.pullback n z.val - F.pullback n z.val ∈ _
    rw [sub_self]
    exact AddSubgroup.zero_mem _

theorem table_mem (j : (chart Q k hn).flows p) :
    table F h k hn j ∈ (chart Q h hn).flows p := by
  obtain ⟨hl,ht,hc⟩ := (solutions k hn p _).mp j.property
  refine (solutions h hn p _).mpr ⟨?_,?_,?_⟩
  · intro σ a b z w hab hzw
    apply hl
    · apply invisible_image F σ
      rwa [F.pullback_extendCochainByZero, F.pullback_extendCochainByZero]
    · apply invisible_image F σ
      rwa [liftClosed_spec, liftClosed_spec]
  · intro v z w
    obtain ⟨a,rfl⟩ := cochains_surjective F n v
    obtain ⟨b,rfl⟩ := closed_surjective F h hn z
    obtain ⟨c,rfl⟩ := closed_surjective F h hn w
    rw [show (pullClosed F n b).val = F.pullback n b.val from rfl,
      ← map_add, ← map_add, table_pullback, table_pullback, table_pullback]
    exact funext fun σ => congrFun (ht a b c) (F.mapSimplex σ)
  · intro v z
    obtain ⟨a,rfl⟩ := cochains_surjective F n v
    obtain ⟨b,rfl⟩ := closed_surjective F h hn z
    rw [table_pullback,incidence_pullback,hc]
    rfl
def flowCycles (Q : Type) [AddCommGroup Q] (p : ℕ) :
    (chart Q k hn).flows p →+ (chart Q h hn).flows p where
  toFun j := ⟨table F h k hn j, table_mem F h k hn j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem flowCycles_pullback (j : (chart Q k hn).flows p)
    (v : Cochain Y n G) (z : closed Y G n) :
    (flowCycles F h k hn Q p j).val (F.pullback n v) (pullClosed F n z) =
      fun σ => j.val v z (F.mapSimplex σ) := table_pullback F h k hn j v z

variable (r : ℕ)

theorem decoration_pullback (j : (chart Q k hn).flows (r+1))
    (hj : j ∈ (chart Q k hn).decorations r) :
    flowCycles F h k hn Q (r+1) j ∈ (chart Q h hn).decorations r := by
  obtain ⟨l,hl,h0,he⟩ := (decorations k hn r j).mp hj
  let m := fun (a : Cochain X n G) (σ : Simplex X r) =>
    l (F.extendCochainByZero n a) (F.mapSimplex σ)
  have mm (v : Cochain Y n G) (σ : Simplex X r) :
      m (F.pullback n v) σ = l v (F.mapSimplex σ) := by
    apply hl
    apply invisible_image F σ
    rw [F.pullback_extendCochainByZero, sub_self]
    exact AddSubgroup.zero_mem _
  refine (decorations h hn r _).mpr ⟨m,?_,?_,?_⟩
  · intro σ a b hab
    apply hl
    apply invisible_image F σ
    rwa [F.pullback_extendCochainByZero,F.pullback_extendCochainByZero]
  · funext σ
    simp [m,h0]
  · intro v z
    obtain ⟨a,rfl⟩ := cochains_surjective F n v
    obtain ⟨b,rfl⟩ := closed_surjective F h hn z
    have key : m (F.pullback n a) - m (F.pullback n a + (pullClosed F n b).val) =
        fun σ => (l a - l (a+b.val)) (F.mapSimplex σ) := by
      rw [show (pullClosed F n b).val = F.pullback n b.val from rfl, ← map_add]
      funext σ
      simp only [Pi.sub_apply,mm]
    rw [flowCycles_pullback, key, incidence_pullback, he]

/-- Restrict a class directly from its local tables. -/
def flowPull (Q : Type) [AddCommGroup Q] :
    Classes Q k hn r →+ Classes Q h hn r :=
  QuotientAddGroup.map _ _ (flowCycles F h k hn Q (r+1))
    (fun j hj => decoration_pullback F h k hn r j hj)

theorem flowPull_mk (j : (chart Q k hn).flows (r+1)) :
    flowPull F h k hn r Q (j : Classes Q k hn r) =
      (flowCycles F h k hn Q (r+1) j : Classes Q h hn r) := rfl
theorem flowPull_id :
    flowPull (OrderedSimplicialMap.id X) h h hn r Q = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨j,rfl⟩ := Quotient.exists_rep x
  apply congrArg (QuotientAddGroup.mk' ((chart Q h hn).decorations r))
  apply Subtype.ext
  funext v z
  have he : pullClosed (OrderedSimplicialMap.id X) n z = z := by
    apply Subtype.ext
    change (OrderedSimplicialMap.id X).pullback n z.val = z.val
    rw [OrderedSimplicialMap.pullback_id]
    rfl
  have e := flowCycles_pullback (OrderedSimplicialMap.id X) h h hn j v z
  simpa only [he, OrderedSimplicialMap.pullback_id, LinearMap.id_apply,
    OrderedSimplicialMap.mapSimplex_id] using e

theorem flowPull_comp {U : Type} [LinearOrder U] [Fintype U]
    {Z : AbstractSimplicialComplex U} (H : OrderedSimplicialMap Y Z)
    (m : ReducedLinks Z G d) :
    (flowPull F h k hn r Q).comp (flowPull H k m hn r Q) =
      flowPull (H.comp F) h m hn r Q := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨j,rfl⟩ := Quotient.exists_rep x
  apply congrArg (QuotientAddGroup.mk' ((chart Q h hn).decorations r))
  apply Subtype.ext
  funext v z
  obtain ⟨a,rfl⟩ := cochains_surjective (H.comp F) n v
  obtain ⟨b,rfl⟩ := closed_surjective (H.comp F) h hn z
  have he : pullClosed (H.comp F) n b = pullClosed F n (pullClosed H n b) :=
    Subtype.ext (LinearMap.congr_fun (H.pullback_comp F n) b.val)
  rw [flowCycles_pullback (H.comp F), he, H.pullback_comp, LinearMap.comp_apply,
    flowCycles_pullback F]
  simp only [flowCycles_pullback H, OrderedSimplicialMap.mapSimplex_comp]

end Restrictions

open Braiding.Time.DK (Cycles normalized_representative)
variable {V W G Q : Type} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  [AddCommGroup G] [AddCommGroup Q] {X : AbstractSimplicialComplex V}
  {Y : AbstractSimplicialComplex W} (F : OrderedSimplicialMap X Y) {n r d : ℕ}
  (h : ReducedLinks X G d) (k : ReducedLinks Y G d) (hn : n < d)

theorem cycleFlow_pullback (f : Cycles G Q (n+1) (r+1)) :
    flowCycles F h k hn Q (r+1) (cycleFlow k hn Q (r+1) f) = cycleFlow h hn Q (r+1) f := by
  apply Subtype.ext
  funext v z
  obtain ⟨a,rfl⟩ := cochains_surjective F n v
  obtain ⟨b,rfl⟩ := closed_surjective F h hn z
  rw [flowCycles_pullback]
  exact funext fun σ => (readout_pullback F n (r+1) f.val a b σ).symm

theorem cylinder_pullback (u : Time.EM.Cohomology G Q (n+1) (r+1)) :
    flowPull F h k hn r Q (cylinder k hn Q r u) = cylinder h hn Q r u := by
  obtain ⟨f,_,rfl⟩ := normalized_representative G Q (n+1) (r+1) u
  rw [cylinder_mk,flowPull_mk,cycleFlow_pullback,cylinder_mk]

variable (hx : SphereLinks X d) (hy : SphereLinks Y d) (hr : r+1 < d ∨ Subsingleton Q)

/-- Spatial naturality for ordered relabellings, and more generally for
ordered embeddings between spheres of equal dimension. -/
theorem sphereIntegralIso_pullback (u : Time.EM.Cohomology G Q (n+1) (r+1)) :
    flowPull F hx.reduced hy.reduced hn r Q (sphereIntegralIso G Q hy hn hr u) =
      sphereIntegralIso G Q hx hn hr u :=
  cylinder_pullback F hx.reduced hy.reduced hn u

/-- Restriction is an additive equivalence, with the formula constructed
directly on local flow tables as forward map. -/
def flowEquiv (G Q : Type) [AddCommGroup G] [AddCommGroup Q]
    (hr : r+1 < d ∨ Subsingleton Q) :
    Classes Q (hy.reduced (Q:=G)) hn r ≃+ Classes Q (hx.reduced (Q:=G)) hn r :=
  AddEquiv.ofBijective (flowPull F hx.reduced hy.reduced hn r Q) (by
    let e := (sphereIntegralIso G Q hy hn hr).symm.trans (sphereIntegralIso G Q hx hn hr)
    have eq : ⇑(flowPull F hx.reduced hy.reduced hn r Q) = ⇑e := by
      funext x
      obtain ⟨u,rfl⟩ := (sphereIntegralIso G Q hy hn hr).surjective x
      rw [sphereIntegralIso_pullback F hn hx hy hr]
      exact (congrArg (sphereIntegralIso G Q hx hn hr)
        ((sphereIntegralIso G Q hy hn hr).symm_apply_apply u)).symm
    rw [eq]
    exact e.bijective)

theorem flowEquiv_apply (x : Classes Q (hy.reduced (Q:=G)) hn r) :
    flowEquiv F hn hx hy G Q hr x = flowPull F hx.reduced hy.reduced hn r Q x := rfl

theorem sphereIntegralIso_symm_pullback (x : Classes Q (hy.reduced (Q:=G)) hn r) :
    (sphereIntegralIso G Q hx hn hr).symm (flowPull F hx.reduced hy.reduced hn r Q x) =
      (sphereIntegralIso G Q hy hn hr).symm x := by
  obtain ⟨u,rfl⟩ := (sphereIntegralIso G Q hy hn hr).surjective x
  rw [sphereIntegralIso_pullback F hn hx hy hr, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]

#print axioms sphereIntegralIso_pullback
#print axioms flowEquiv

end Braiding.Interval.Spatial
