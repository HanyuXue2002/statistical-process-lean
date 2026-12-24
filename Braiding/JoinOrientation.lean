import Braiding.LadderClass

/-! Comparison with the basis that reads the last term of the ladder
directly. This keeps track of the old map even when the join reverses
the generator of the coefficient group in the input field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Braiding.Time.Ladder
open Descent Link
variable {V G Q : Type} [LinearOrder V] [Fintype V] [AddCommGroup G] [AddCommGroup Q]
variable {X : AbstractSimplicialComplex V} {d n r q s : ℕ}

def orientField (x : EM G q s) : EM G q s where
  z e := joinCoordinate G q (x.z e)
  closed e := by
    change alt (fun i => (joinCoordinate G q).toAddMonoidHom (x.z ((del i).trans e))) = 0
    rw [← map_alt, x.closed, map_zero]

theorem orientField_twice (x : EM G q s) : orientField (orientField x) = x := by
  apply EM.based_ext
  intro e
  change Join.orient q • Join.orient q • x.z e.val = _
  rw [← mul_zsmul,Join.orient_sq,one_zsmul]

def orientCycle (ν : ((EM.base G Q q).d (s+1)).ker) :
    ((EM.base G Q q).d (s+1)).ker :=
  ⟨fun x => ν.val (orientField x), by
    rw [AddMonoidHom.mem_ker]
    funext x
    exact congrFun (AddMonoidHom.mem_ker.mp ν.property) (orientField x)⟩

theorem orientCycle_twice (ν : ((EM.base G Q q).d (s+1)).ker) :
    orientCycle (orientCycle ν) = ν :=
  Subtype.ext (funext fun x => congrArg ν.val (orientField_twice x))

def rawAugment (G : Type) [AddCommGroup G] (n : ℕ)
    (h : ReducedLinks X Q d) (hd : 0 < d) :
    Augmentation ((view X G n).tables X Q) (EM.base G Q (n+1)) := by
  let a := (distinct_of_reduced h hd).choose
  have hab : ∃ b, a ≠ b := (distinct_of_reduced h hd).choose_spec
  exact (rawCommon X G n).augmentation (caps X G n).cut
    (constants_of_links (vanishing_of_reduced h) hd) hab.choose_spec

variable (hG : ReducedLinks X G d) (hQ : ReducedLinks X Q d)
variable (hn : n < d) (hp : r+1 < d)

def rawClassification :
    EM.Cohomology G Q (n+1) (r+1) ≃+ Classes Q hG hn r :=
  (chart Q hG hn).timeFirstClassification (rawAugment G n hQ (by omega)) r
    (space G n hQ hp) (timeExact X G n Q)

theorem classification_raw (ν : ((EM.base G Q (n+1)).d (r+2)).ker) :
    classification hG hQ hn hp (ν : EM.Cohomology G Q (n+1) (r+1)) =
      rawClassification hG hQ hn hp (orientCycle ν : EM.Cohomology G Q (n+1) (r+1)) := by
  let B := EM.base G Q (n+1)
  let mk := QuotientAddGroup.mk' (B.bd (r+1)).range
  let C := chart Q hG hn
  let A := augment G n hQ (lt_trans (Nat.succ_pos _) hp)
  let A' := rawAugment G n hQ (lt_trans (Nat.succ_pos _) hp)
  let w := Tables.timeSign (r+1)
  change C.classification A r (space G n hQ hp) (timeExact X G n Q) (w • mk ν) =
    C.classification A' r (space G n hQ hp) (timeExact X G n Q) (w • mk (orientCycle ν))
  have left : w • mk ν = mk (w • ν) := (map_zsmul mk w ν).symm
  have right : w • mk (orientCycle ν) = mk (w • orientCycle ν) :=
    (map_zsmul mk w (orientCycle ν)).symm
  rw [left, right]
  let D := (view X G n).tables X Q
  let hs := space G n hQ hp
  let ht := timeExact X G n Q
  let post := (D.descend hs ht (r+1) (Nat.le_refl _) 0).symm.trans (C.toFlows r hs ht)
  have eq : A.pullCycle (r+1) (w • ν) = A'.pullCycle (r+1) (w • orientCycle ν) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply Finsupp.ext
    intro σ
    change w • ν.val ((joinTop X G n).get x) = w • ν.val (orientField ((top X G n).get x))
    rfl
  exact congrArg (fun a => post (D.cls 0 (r+1) a)) eq

end Braiding.Time.Ladder
