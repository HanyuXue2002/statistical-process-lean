import Braiding.ReadMap
import Mathlib.Algebra.Group.TransferInstance

/-! Exact comparison for two notions of locality on the same orbit.
The two tests are identities of submodules of the free integral group
on triangles. They use the actual ZZ and associativity rows. -/
noncomputable section
namespace Braiding
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport
variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Fintype F]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable {J : Type*} [Fintype J]
variable {T P : J → Type*} [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (P i)]
variable (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d)
variable (M : FacetRestrictionData (Facet:=J) (CAt:=T) (BAt:=P) d)

abbrev K := LinearMap.ker (readBoundary L)

structure Enlargement where
  read : ReadMap L M
  move : ∀ s, read.move s = s
  state : ∀ a, read.state a = a

namespace Enlargement
variable {L M} (e : Enlargement L M)

theorem unchanged (c : Multiplier L) : (e.read.pull c).value = c.value := by
  funext x
  simp only [ReadMap.pull,e.move,e.state]

include e in
theorem kernel_le : K M ≤ K L := by
  intro x hx
  apply (mem_iff_annihilator _ _).mpr
  intro χ hχ
  obtain ⟨f,hf⟩ := (annihilates_kernel_iff (readBoundary L) χ).mp hχ
  obtain ⟨g,hg⟩ := e.read.edge (phaseTableEquiv.symm f)
  have eq : evaluate (phaseTableEquiv.symm f) = f := phaseTableEquiv.apply_symm_apply _
  simp only [eq,e.move,e.state] at hg
  have he : (evaluate g).comp (readBoundary M) = χ := by
    rw [← hf]
    ext y
    simp [readBoundary,hg]
  rw [← he,LinearMap.comp_apply,show readBoundary M x=0 from hx,map_zero]

include e in
theorem relations_le : relations M ≤ relations L := by
  intro x hx
  apply (mem_iff_annihilator _ _).mpr
  intro χ hχ
  let f := phaseTableEquiv.symm χ
  have hf : evaluate f = χ := phaseTableEquiv.apply_symm_apply _
  obtain ⟨m,hm⟩ := (character_iff L f).mp (hf.symm ▸ hχ)
  rw [← hf,← hm,← e.unchanged m]
  exact (character_iff M _).mpr ⟨e.read.pull m,rfl⟩ x hx

def integral : IntegralProcesses M →ₗ[ℤ] IntegralProcesses L :=
  Submodule.mapQ _ _ (Submodule.inclusion e.kernel_le)
    (fun _ hx => e.relations_le hx)

theorem pairing (a : Classes L) : multiplierClassification M (e.read.onClasses a) =
    (multiplierClassification L a).comp e.integral := by
  induction a using Quotient.inductionOn with | _ m =>
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ x
    change evaluate (e.read.pull m).value y.val = evaluate m.value y.val
    rw [e.unchanged]

theorem bijective_iff : Function.Bijective e.read.onClasses ↔ Function.Bijective e.integral := by
  let dual := fun χ : IntegralProcesses L →ₗ[ℤ] Phase => χ.comp e.integral
  have eq : multiplierClassification M ∘ e.read.onClasses = dual ∘ multiplierClassification L :=
    funext e.pairing
  rw [← Equiv.comp_bijective _ (multiplierClassification M),eq,Equiv.bijective_comp]
  exact dual_bijective_iff e.integral

theorem integral_injective_iff :
    Function.Injective e.integral ↔ K M ⊓ relations L = relations M := by
  let p := identitiesInInvariant (relations M) (K M)
  let q := identitiesInInvariant (relations L) (K L)
  have hy (x : K M) : e.integral (p.mkQ x) = q.mkQ ⟨x.val,e.kernel_le x.property⟩ := rfl
  constructor
  · intro hin
    refine le_antisymm ?_ (le_inf (relations_le_kernel M) e.relations_le)
    intro x hx
    let y : K M := ⟨x,hx.1⟩
    have h : p.mkQ y = 0 := by
      apply hin
      rw [hy,map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx.2
    exact (Submodule.Quotient.mk_eq_zero p).mp h
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := p.mkQ_surjective x
    rw [hy] at hx
    apply (Submodule.Quotient.mk_eq_zero p).mpr
    change y.val ∈ relations M
    rw [← h]
    exact ⟨y.property,(Submodule.Quotient.mk_eq_zero q).mp hx⟩

theorem integral_surjective_iff :
    Function.Surjective e.integral ↔ K M ⊔ relations L = K L := by
  let p := identitiesInInvariant (relations M) (K M)
  let q := identitiesInInvariant (relations L) (K L)
  have hy (x : K M) : e.integral (p.mkQ x) = q.mkQ ⟨x.val,e.kernel_le x.property⟩ := rfl
  constructor
  · intro hs
    refine le_antisymm (sup_le e.kernel_le (relations_le_kernel L)) ?_
    intro x hx
    obtain ⟨u,hu⟩ := hs (q.mkQ ⟨x,hx⟩)
    obtain ⟨y,rfl⟩ := p.mkQ_surjective u
    rw [hy] at hu
    exact Submodule.mem_sup.mpr ⟨y.val,y.property,x-y.val,
      (Submodule.Quotient.eq q).mp hu.symm,add_sub_cancel _ _⟩
  · intro h x
    obtain ⟨y,rfl⟩ := q.mkQ_surjective x
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (show y.val ∈ K M ⊔ relations L by
      rw [h]; exact y.property)
    refine ⟨p.mkQ ⟨a,ha⟩,?_⟩
    rw [hy]
    symm
    apply (Submodule.Quotient.eq q).mpr
    change y.val-a ∈ relations L
    rw [← he,add_sub_cancel_left]
    exact hb

theorem criterion : Function.Bijective e.read.onClasses ↔
    K M ⊓ relations L = relations M ∧ K M ⊔ relations L = K L := by
  rw [e.bijective_iff, Function.Bijective, e.integral_injective_iff, e.integral_surjective_iff]

end Enlargement
end Braiding
