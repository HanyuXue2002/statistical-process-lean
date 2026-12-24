import Braiding.LadderChart

/-! Functoriality of local flows under a homomorphism on the labels and
a homomorphism on the values. The formulas preserve locality and descend
through the actual subgroup of elementary decorations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval.Natural
open GeneralSphereT.SimplicialCochain Braiding.Time.Ladder Braiding.Link Braiding.Descent
open Braiding.Time.View (incidence asFun)
variable {V G G' G'' Q Q' Q'' : Type} [LinearOrder V] [Fintype V]
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G'']
  [AddCommGroup Q] [AddCommGroup Q'] [AddCommGroup Q'']

section Spatial
variable (X : AbstractSimplicialComplex V) (n : ℕ) (φ : G' →+ G)

def coeff : Cochain X n G' →+ Cochain X n G where
  toFun v := Finsupp.equivFunOnFinite.symm (fun σ => φ (v σ))
  map_zero' := Finsupp.ext fun _ => map_zero φ
  map_add' _ _ := Finsupp.ext fun _ => map_add φ _ _

omit [LinearOrder V] in
theorem coeff_apply (v : Cochain X n G') (σ : Simplex X n) :
    coeff X n φ v σ = φ (v σ) := rfl

theorem coeff_d (v : Cochain X n G') :
    coboundary X n (coeff X n φ v) = coeff X (n+1) φ (coboundary X n v) := by
  apply Finsupp.ext
  intro σ
  simp only [coeff_apply, coboundary_apply, map_sum, map_zsmul]

def closedMap : closed X G' n →+ closed X G n :=
  ((coeff X n φ).comp (closed X G' n).subtype).codRestrict _ fun z => by
    change coboundary X n (coeff X n φ z.val) = 0
    rw [coeff_d, show coboundary X n z.val = 0 from z.property, map_zero]

theorem incidence_map (ψ : Q →+ Q') (f : Simplex X n → Q) :
    incidence X Q' n (fun σ => ψ (f σ)) = fun σ => ψ (incidence X Q n f σ) := by
  have he : (asFun X Q' n).symm (fun σ => ψ (f σ)) =
      coeff X n ψ ((asFun X Q n).symm f) := Finsupp.ext fun _ => rfl
  funext σ
  change coboundary X n ((asFun X Q' n).symm (fun σ => ψ (f σ))) σ = _
  rw [he, coeff_d]
  rfl

theorem invisible_map {p : ℕ} (σ : Simplex X p) {a b : Cochain X n G'}
    (hab : a-b ∈ invisible X G' n p σ) :
    coeff X n φ a - coeff X n φ b ∈ invisible X G n p σ :=
  (invisible_on_faces X G n p σ _ _).mpr fun τ hτ =>
    congrArg φ ((invisible_on_faces X G' n p σ a b).mp hab τ hτ)
end Spatial

variable {X : AbstractSimplicialComplex V} {d n : ℕ}
  (h : ReducedLinks X G d) (h' : ReducedLinks X G' d) (hn : n < d)
  (r : ℕ) (φ : G' →+ G) (ψ : Q →+ Q')

/-- Restrict both inputs along φ, and apply ψ to the answer. -/
def flowCycles : (chart Q h hn).flows (r+1) →+ (chart Q' h' hn).flows (r+1) where
  toFun j := ⟨fun a z σ => ψ (j.val (coeff X n φ a) (closedMap X n φ z) σ), by
    obtain ⟨hl,ht,hc⟩ := (solutions h hn _ _).mp j.property
    refine (solutions h' hn _ _).mpr ⟨?_,?_,?_⟩
    · intro σ a b z w hab hzw
      exact congrArg ψ (hl σ _ _ (closedMap X n φ z) (closedMap X n φ w)
        (invisible_map X n φ σ hab) (invisible_map X n φ σ hzw))
    · intro a z w
      funext σ
      simp only [Pi.add_apply, map_add (coeff X n φ), map_add (closedMap X n φ),
        ← map_add ψ]
      exact congrArg ψ (congrFun (ht (coeff X n φ a) (closedMap X n φ z)
        (closedMap X n φ w)) σ)
    · intro a z
      rw [incidence_map, hc]
      exact funext fun _ => map_zero ψ⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_zero ψ)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => map_add ψ _ _)

theorem flowCycles_apply (j : (chart Q h hn).flows (r+1)) (a : Cochain X n G')
    (z : closed X G' n) (σ : Simplex X (r+1)) :
    (flowCycles h h' hn r φ ψ j).val a z σ =
      ψ (j.val (coeff X n φ a) (closedMap X n φ z) σ) := rfl

theorem map_decoration (j : (chart Q h hn).flows (r+1))
    (hj : j ∈ (chart Q h hn).decorations r) :
    flowCycles h h' hn r φ ψ j ∈ (chart Q' h' hn).decorations r := by
  obtain ⟨l,hl,h0,he⟩ := (decorations h hn r j).mp hj
  let k : Cochain X n G' → Simplex X r → Q' := fun a σ => ψ (l (coeff X n φ a) σ)
  refine (decorations h' hn r _).mpr ⟨k,?_,?_,?_⟩
  · intro σ a b hab
    exact congrArg ψ (hl σ _ _ (invisible_map X n φ σ hab))
  · funext σ
    simp [k,h0]
  · intro a z
    have sub : k a - k (a+z.val) =
        fun σ => ψ ((l (coeff X n φ a) - l (coeff X n φ a + (closedMap X n φ z).val)) σ) := by
      funext σ
      simp only [k, Pi.sub_apply, map_sub, map_add]
      rfl
    rw [sub, incidence_map, ← he]
    rfl

/-- Action of the two coefficient maps on the flow quotient. -/
def flowMap : Classes Q h hn r →+ Classes Q' h' hn r :=
  QuotientAddGroup.map _ _ (flowCycles h h' hn r φ ψ) (fun j hj =>
    map_decoration h h' hn r φ ψ j hj)

theorem flowMap_mk (j : (chart Q h hn).flows (r+1)) :
    flowMap h h' hn r φ ψ (j : Classes Q h hn r) =
      (flowCycles h h' hn r φ ψ j : Classes Q' h' hn r) := rfl

theorem flowMap_id :
    flowMap h h hn r (AddMonoidHom.id G) (AddMonoidHom.id Q) =
      AddMonoidHom.id (Classes Q h hn r) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨j,rfl⟩ := Quotient.exists_rep x
  apply congrArg (QuotientAddGroup.mk' ((chart Q h hn).decorations r))
  apply Subtype.ext
  funext a z σ
  rw [flowCycles_apply, show coeff X n (AddMonoidHom.id G) a = a from
    Finsupp.ext fun _ => rfl, show closedMap X n (AddMonoidHom.id G) z = z from
    Subtype.ext (Finsupp.ext fun _ => rfl)]
  rfl

theorem flowMap_comp (h'' : ReducedLinks X G'' d) (φ' : G'' →+ G') (ψ' : Q' →+ Q'') :
    (flowMap h' h'' hn r φ' ψ').comp (flowMap h h' hn r φ ψ) =
      flowMap h h'' hn r (φ.comp φ') (ψ'.comp ψ) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨j,rfl⟩ := Quotient.exists_rep x
  apply congrArg (QuotientAddGroup.mk' ((chart Q'' h'' hn).decorations r))
  apply Subtype.ext
  funext a z σ
  rw [flowCycles_apply, flowCycles_apply, flowCycles_apply,
    show coeff X n φ (coeff X n φ' a) = coeff X n (φ.comp φ') a from Finsupp.ext fun _ => rfl,
    show closedMap X n φ (closedMap X n φ' z) = closedMap X n (φ.comp φ') z from
      Subtype.ext (Finsupp.ext fun _ => rfl)]
  rfl

end Braiding.Interval.Natural
