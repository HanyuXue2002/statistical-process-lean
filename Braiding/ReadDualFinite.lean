import Braiding.ReadMap
import Formalization.PrimitiveQuotient
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Finiteness.Finsupp

/-! The integral quotient on a finite configuration space is finitely
generated. This is enough to turn a monomorphism of its circle dual
into an isomorphism between duals of isomorphic integral groups. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Braiding.ReadMap
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport
open FacetRestrictionData

theorem primitive_finite {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Finite C]
    {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
    {d : C →+ B} (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d) :
    Module.Finite ℤ (TPrime L) := by
  have : Module.Finite ℤ (C →₀ ℤ) := inferInstance
  have : IsNoetherian ℤ (C →₀ ℤ) := inferInstance
  have : IsNoetherian ℤ (RedDist C) := inferInstance
  have : IsNoetherian ℤ (Zprim L) := inferInstance
  exact Module.Finite.of_surjective (BprimInZprim L).mkQ (BprimInZprim L).mkQ_surjective

theorem dual_bijective_of_injective {A B Z W : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (i : B ≃ₗ[ℤ] A) (f : B →ₗ[ℤ] A)
    (e : Z ≃ (A →ₗ[ℤ] Phase)) (e' : W ≃ (B →ₗ[ℤ] Phase)) (g : Z → W)
    (h : ∀ z, e' (g z) = (e z).comp f) (hi : Function.Injective g) :
    Function.Bijective g := by
  let dual := fun χ : A →ₗ[ℤ] Phase => χ.comp f
  have eq : e' ∘ g = dual ∘ e := funext h
  have hin : Function.Injective dual := by
    intro a b hab
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    exact congrArg e (hi (e'.injective ((h x).trans (hab.trans (h y).symm))))
  have hsur : Function.Surjective f := by
    intro y
    apply (mem_iff_annihilator (LinearMap.range f) y).mpr
    intro χ hχ
    have h0 : dual χ = dual 0 := LinearMap.ext fun t => hχ (f t) ⟨t,rfl⟩
    rw [hin h0]
    rfl
  rw [← Equiv.comp_bijective g e',eq,Equiv.bijective_comp]
  exact (dual_bijective_iff f).mpr
    (OrzechProperty.bijective_of_surjective_of_injective i.toLinearMap f i.injective hsur)

end Braiding.ReadMap
