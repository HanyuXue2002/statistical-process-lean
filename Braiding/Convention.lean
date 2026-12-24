import Braiding.ReadMap
import Mathlib.Algebra.Group.TransferInstance

/-!
# From the hopping to the gauge convention

The input state is unchanged. A gauge label s is paired with the hopping
label −s, which changes the background by −d s. Coefficient conjugation
negates the phase, without reversing the two factors in a product.
-/

noncomputable section
namespace Braiding
open OpenDisk.PhaseDuality GeneralSphereT.PathAlgebra GeneralSphereT.Transport

variable {C B F : Type*} [AddCommGroup C] [AddCommGroup B] [Fintype F]
variable {S A : F → Type*} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (A i)]
variable {d : C →+ B}
variable (L : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) d)

/-- Gauge transitions use the same restrictions but the opposite coboundary. -/
def reverse : FacetRestrictionData (Facet:=F) (CAt:=S) (BAt:=A) (-d) where
  primitiveRes := L.primitiveRes
  physicalRes := L.physicalRes
  localD i := -L.localD i
  commutes i := by
    ext s
    change L.physicalRes i (-(d s)) = -L.localD i (L.primitiveRes i s)
    rw [map_neg]
    exact congrArg Neg.neg (DFunLike.congr_fun (L.commutes i) s)

private def toGauge : ReadMap L (reverse L) where
  move := -AddMonoidHom.id C
  state := AddMonoidHom.id B
  square s := (map_neg d s).symm
  carrier := id
  label _ := Neg.neg
  field _ := id
  readMove i s := (map_neg (L.primitiveRes i) s).symm
  readState _ _ := rfl

private def toHopping : ReadMap (reverse L) L where
  move := -AddMonoidHom.id C
  state := AddMonoidHom.id B
  square s := by
    change d s = -d (-s)
    rw [map_neg, neg_neg]
  carrier := id
  label _ := Neg.neg
  field _ := id
  readMove i s := (map_neg (L.primitiveRes i) s).symm
  readState _ _ := rfl

variable {L}

private def conjugate (m : Multiplier L) : Multiplier L where
  value := -m.value
  localTable := by
    obtain ⟨f,hf⟩ := m.localTable
    refine ⟨-f,fun x => ?_⟩
    change -m.value x = phaseTableEquiv (-f) (triangleRead L x)
    rw [hf, map_neg]
    rfl
  assoc r t s a := by
    simp only [Pi.neg_apply, ← neg_add, m.assoc]
  zz z w a hz hw := congrArg Neg.neg (m.zz z w a hz hw)

private theorem conjugate_basis {m n : Multiplier L} (h : Equivalent L m.value n.value) :
    Equivalent L (conjugate m).value (conjugate n).value := by
  rw [equivalent_iff] at h ⊢
  intro x hx
  change phaseTableEquiv (-n.value) x = phaseTableEquiv (-m.value) x
  rw [map_neg, map_neg]
  exact congrArg Neg.neg (h x hx)

/-- The operator paired with T(s) is U(−s), with the same source field. -/
def asT (m : Multiplier L) : Multiplier (reverse L) :=
  conjugate ((toGauge L).pull m)

def asU (m : Multiplier (reverse L)) : Multiplier L :=
  conjugate ((toHopping L).pull m)

@[simp] theorem asT_value (m : Multiplier L) (t s : C) (a : B) :
    (asT m).value (t,s,a) = -m.value (-t,-s,a) := rfl

@[simp] theorem asU_value (m : Multiplier (reverse L)) (t s : C) (a : B) :
    (asU m).value (t,s,a) = -m.value (-t,-s,a) := rfl

private theorem mult_ext {m n : Multiplier L} (h : m.value = n.value) : m = n := by
  cases m
  cases n
  cases h
  rfl

@[simp] theorem asU_asT (m : Multiplier L) : asU (asT m) = m := by
  apply mult_ext
  funext ⟨t,s,a⟩
  simp

@[simp] theorem asT_asU (m : Multiplier (reverse L)) : asT (asU m) = m := by
  apply mult_ext
  funext ⟨t,s,a⟩
  simp

/-- The same simultaneous local rephasing criterion in both conventions. -/
theorem asT_equivalent_iff (m n : Multiplier L) :
    Equivalent (reverse L) (asT m).value (asT n).value ↔ Equivalent L m.value n.value := by
  constructor
  · intro h
    have k : Equivalent L (asU (asT m)).value (asU (asT n)).value :=
      conjugate_basis ((toHopping L).basis h)
    simpa only [asU_asT] using k
  · intro h
    exact conjugate_basis ((toGauge L).basis h)

variable (L)

/-- The pair of sign changes is invertible even before passing to classes. -/
def convention : Classes L ≃ Classes (reverse L) where
  toFun := Quotient.map asT (fun m n h =>
    (classCharacter_eq_iff _ _ _).mpr ((asT_equivalent_iff m n).mpr ((classCharacter_eq_iff L m n).mp h)))
  invFun := Quotient.map asU (fun m n h =>
    (classCharacter_eq_iff L _ _).mpr (conjugate_basis
      ((toHopping L).basis ((classCharacter_eq_iff (reverse L) m n).mp h))))
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with | _ m =>
      change Quotient.mk _ (asU (asT m)) = Quotient.mk _ m
      rw [asU_asT]
  right_inv := by
    intro x
    induction x using Quotient.inductionOn with | _ m =>
      change Quotient.mk _ (asT (asU m)) = Quotient.mk _ m
      rw [asT_asU]

@[simp] theorem convention_mk (m : Multiplier L) :
    convention L (Quotient.mk _ m) = Quotient.mk _ (asT m) := rfl


section Addition

/-- Use the same transferred addition as multiplierClassification. This
instance is confined to this section. -/
local instance : AddCommGroup (Classes L) :=
  (multiplierClassification L).addCommGroup

private def plusMult (m n : Multiplier L) : Multiplier L where
  value := m.value + n.value
  localTable := by
    obtain ⟨f,hf⟩ := m.localTable
    obtain ⟨g,hg⟩ := n.localTable
    refine ⟨f+g,fun x => ?_⟩
    change m.value x + n.value x = phaseTableEquiv (f+g) (triangleRead L x)
    rw [hf, hg, map_add]
    rfl
  assoc r t s a := by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, m.assoc, n.assoc, add_add_add_comm]
  zz z w a hz hw := congrArg₂ (· + ·) (m.zz z w a hz hw) (n.zz z w a hz hw)

/-- Addition on the quotient acts pointwise on representative tables. -/
theorem classes_mk_add (m n t : Multiplier L) (h : t.value = m.value + n.value) :
    (Quotient.mk _ m : Classes L) + Quotient.mk _ n = Quotient.mk _ t := by
  let e := multiplierClassification L
  apply e.injective
  refine (e.apply_symm_apply _).trans ?_
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (identitiesInInvariant _ _).mkQ_surjective y
  change evaluate m.value z.val + evaluate n.value z.val = evaluate t.value z.val
  rw [h]
  exact (LinearMap.congr_fun (phaseTableEquiv.map_add m.value n.value) z.val).symm

def conventionAdd : Classes L ≃+ Classes (reverse L) where
  toEquiv := convention L
  map_add' := by
    intro x y
    induction x using Quotient.inductionOn with | _ m =>
      induction y using Quotient.inductionOn with | _ n =>
        change convention L (Quotient.mk _ m + Quotient.mk _ n) =
          convention L (Quotient.mk _ m) + convention L (Quotient.mk _ n)
        rw [classes_mk_add L m n (plusMult L m n) rfl, convention_mk, convention_mk, convention_mk]
        symm
        apply classes_mk_add
        funext ⟨t,s,a⟩
        rw [asT_value, Pi.add_apply, asT_value, asT_value]
        exact neg_add _ _

end Addition
end Braiding
