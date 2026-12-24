import Braiding.TimeKClass

/-! Change of both coefficient groups in the simplicial cocycle model.
The first argument acts by precomposition, the second by postcomposition.
The formulas also describe the transported action in the Dold–Kan model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval.Natural
open Braiding.Time Opposite Simplicial

variable {G G' G'' Q Q' Q'' : Type}
  [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G'']
  [AddCommGroup Q] [AddCommGroup Q'] [AddCommGroup Q'']
variable (q p : ℕ) (φ : G' →+ G) (ψ : Q →+ Q')

/-- Apply the coefficient homomorphism to each ordered face of a simplex. -/
def mapEM (x : EM G' q p) : EM G q p where
  z e := φ (x.z e)
  closed e := by rw [← map_alt, x.closed, map_zero]

theorem mapEM_face (x : EM G' q (p+1)) (i : Fin (p+2)) :
    mapEM q p φ (x.face i) = (mapEM q (p+1) φ x).face i := rfl

def cochainMap : (EM G q p → Q) →+ (EM G' q p → Q') where
  toFun f x := ψ (f (mapEM q p φ x))
  map_zero' := funext fun _ => map_zero ψ
  map_add' _ _ := funext fun _ => map_add ψ _ _

theorem cochainMap_d (f : EM G q p → Q) :
    EM.differential G' Q' q p (cochainMap q p φ ψ f) =
      cochainMap q (p+1) φ ψ (EM.differential G Q q p f) := by
  funext x
  exact (map_alt ψ (fun i => f ((mapEM q (p+1) φ x).face i))).symm

def cyclesMap : ((EM.base G Q q).d (p+1)).ker →+
    ((EM.base G' Q' q).d (p+1)).ker :=
  ((cochainMap q (p+1) φ ψ).comp ((EM.base G Q q).d (p+1)).ker.subtype).codRestrict _
    fun f => by
      change EM.differential G' Q' q (p+1) (cochainMap q (p+1) φ ψ f.val) = 0
      rw [cochainMap_d, show EM.differential G Q q (p+1) f.val = 0 from f.property,
        map_zero]

/-- The induced map on ordinary cohomology in degree p+1. -/
def cohomologyMap : EM.Cohomology G Q q p →+ EM.Cohomology G' Q' q p :=
  QuotientAddGroup.map _ _ (cyclesMap q p φ ψ) (by
    rintro _ ⟨a,rfl⟩
    exact ⟨cochainMap q p φ ψ a, Subtype.ext (cochainMap_d q p φ ψ a)⟩)

theorem cohomologyMap_mk (f : ((EM.base G Q q).d (p+1)).ker) :
    cohomologyMap q p φ ψ (f : EM.Cohomology G Q q p) =
      (cyclesMap q p φ ψ f : EM.Cohomology G' Q' q p) := rfl

theorem cohomologyMap_id :
    cohomologyMap q p (AddMonoidHom.id G) (AddMonoidHom.id Q) =
      AddMonoidHom.id (EM.Cohomology G Q q p) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  exact congrArg (QuotientAddGroup.mk' ((EM.base G Q q).bd p).range)
    (show cyclesMap q p (AddMonoidHom.id G) (AddMonoidHom.id Q) f = f from
      Subtype.ext (funext fun x => congrArg f.val (EM.based_ext fun _ => rfl)))

theorem cohomologyMap_comp (φ' : G'' →+ G') (ψ' : Q' →+ Q'') :
    (cohomologyMap q p φ' ψ').comp (cohomologyMap q p φ ψ) =
      cohomologyMap q p (φ.comp φ') (ψ'.comp ψ) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  rfl

/-- The same action on the actual K simplices used in the prism integral. -/
def mapK (x : (DK.space G' q).obj (op ⦋p⦌)) : (DK.space G q).obj (op ⦋p⦌) :=
  EM.toK G q p (mapEM q p φ ((EM.toK G' q p).symm x))

theorem mapK_toK (x : EM G' q p) :
    mapK q p φ (EM.toK G' q p x) = EM.toK G q p (mapEM q p φ x) := by
  rw [mapK, Equiv.symm_apply_apply]

theorem mapK_face (x : (DK.space G' q).obj (op ⦋p+1⦌)) (i : Fin (p+2)) :
    mapK q p φ ((DK.space G' q).δ i x) = (DK.space G q).δ i (mapK q (p+1) φ x) := by
  obtain ⟨a,rfl⟩ := (EM.toK G' q (p+1)).surjective x
  rw [mapK_toK, show (DK.space G' q).δ i (EM.toK G' q (p+1) a) =
    EM.toK G' q p (a.face i) from (EM.toK_face a i).symm, mapK_toK, mapEM_face]
  exact EM.toK_face _ _

def mapCycle (f : DK.Cycles G Q q p) : DK.Cycles G' Q' q p :=
  ⟨(DK.pull G' Q' q (p+1)).symm (cochainMap q (p+1) φ ψ (DK.pull G Q q (p+1) f.val)),
    by
      rw [AddMonoidHom.mem_ker]
      apply (DK.pull G' Q' q (p+2)).injective
      rw [← DK.commute, AddEquiv.apply_symm_apply, cochainMap_d, DK.commute,
        AddMonoidHom.mem_ker.mp f.property, map_zero, map_zero, map_zero]⟩

theorem mapCycle_apply (f : DK.Cycles G Q q p) (x : (DK.space G' q).obj (op ⦋p+1⦌)) :
    (mapCycle q p φ ψ f).val x = ψ (f.val (mapK q (p+1) φ x)) := rfl

theorem cohomologyMap_label (f : DK.Cycles G Q q p) :
    cohomologyMap q p φ ψ (DK.label G Q q p f) =
      DK.label G' Q' q p (mapCycle q p φ ψ f) := by
  apply congrArg (QuotientAddGroup.mk' ((EM.base G' Q' q).bd p).range)
  apply Subtype.ext
  exact ((DK.pull G' Q' q (p+1)).apply_symm_apply
    (cochainMap q (p+1) φ ψ (DK.pull G Q q (p+1) f.val))).symm

end Braiding.Interval.Natural
