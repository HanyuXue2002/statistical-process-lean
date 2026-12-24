import Braiding.TimeDK
import Braiding.TimeNormalize

/-! The simplicial Dold–Kan model with arbitrary abelian coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CategoryTheory Opposite Simplicial GeneralSphereT.StandardModels
namespace Braiding.Time.DK
variable (G Q : Type) [AddCommGroup G] [AddCommGroup Q] (q p : ℕ)

abbrev space := K (AddCommGrpCat.of G) q
abbrev Cochains := (space G q).obj (op ⦋p⦌) → Q
abbrev Cycles := ↥(diff (space G q) Q (p+1)).ker

def Normalized (f : Cochains G Q q (p+1)) : Prop :=
  ∀ (i : Fin (p+1)) (x : (space G q).obj (op ⦋p⦌)), f ((space G q).σ i x) = 0

def pull : Cochains G Q q p ≃+ (EM G q p → Q) where
  toFun f x := f (EM.toK G q p x)
  invFun f x := f ((EM.toK G q p).symm x)
  left_inv f := funext fun x => congrArg f ((EM.toK G q p).apply_symm_apply x)
  right_inv f := funext fun x => congrArg f ((EM.toK G q p).symm_apply_apply x)
  map_add' _ _ := rfl

theorem commute (f : Cochains G Q q p) :
    EM.differential G Q q p (pull G Q q p f) =
      pull G Q q (p+1) (diff (space G q) Q p f) := by
  funext x
  change alt (fun i => f (EM.toK G q p (x.face i))) = _
  simp only [EM.toK_face]
  rfl

def convertCycle : Cycles G Q q p →+ ((EM.base G Q q).d (p+1)).ker :=
  ((pull G Q q (p+1)).toAddMonoidHom.comp
    (diff (space G q) Q (p+1)).ker.subtype).codRestrict _ fun f => by
      change EM.differential G Q q (p+1) (pull G Q q (p+1) f.val) = 0
      rw [commute, AddMonoidHom.mem_ker.mp f.property, map_zero]

def label : Cycles G Q q p →+ EM.Cohomology G Q q p :=
  (QuotientAddGroup.mk' ((EM.base G Q q).bd p).range).comp (convertCycle G Q q p)

theorem label_zero_iff (f : Cycles G Q q p) :
    label G Q q p f = 0 ↔ ∃ b, diff (space G q) Q p b = f.val := by
  have key : label G Q q p f = 0 ↔
      convertCycle G Q q p f ∈ ((EM.base G Q q).bd p).range :=
    QuotientAddGroup.eq_zero_iff _
  rw [key, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (pull G Q q p).surjective b
    refine ⟨a, (pull G Q q (p+1)).injective ?_⟩
    rw [← commute]
    exact congrArg Subtype.val hb
  · rintro ⟨b, hb⟩
    refine ⟨pull G Q q p b, Subtype.ext ?_⟩
    exact (commute G Q q p b).trans (congrArg (pull G Q q (p+1)) hb)

theorem label_eq_iff (f g : Cycles G Q q p) :
    label G Q q p f = label G Q q p g ↔
      ∃ b, diff (space G q) Q p b = f.val - g.val := by
  rw [← sub_eq_zero, ← map_sub, label_zero_iff]
  rfl

theorem normalized_representative (u : EM.Cohomology G Q q p) :
    ∃ f : Cycles G Q q p, Normalized G Q q p f.val ∧ label G Q q p f = u := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep u
  obtain ⟨g,hg⟩ := (pull G Q q (p+1)).surjective a.val
  have hc : diff (space G q) Q (p+1) g = 0 := by
    apply (pull G Q q (p+2)).injective
    rw [← commute, hg, map_zero]
    exact a.property
  obtain ⟨b,hb⟩ := normalize (space G q) Q p g hc
  let f : Cycles G Q q p := ⟨g - diff (space G q) Q p b, by
    rw [AddMonoidHom.mem_ker, map_sub, hc, diff_sq, sub_zero]⟩
  let w : Cycles G Q q p := ⟨g,hc⟩
  have hw : convertCycle G Q q p w = a := Subtype.ext hg
  refine ⟨f,hb,?_⟩
  have eq : label G Q q p w = label G Q q p f :=
    (label_eq_iff G Q q p w f).mpr ⟨b,(sub_sub_cancel g _).symm⟩
  rw [← eq]
  exact congrArg (QuotientAddGroup.mk' ((EM.base G Q q).bd p).range) hw

end Braiding.Time.DK
