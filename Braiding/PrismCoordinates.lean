import Braiding.PrismTip
import Braiding.JoinRead

/-!
# Coordinates of the single-apex classifying simplex

For a face in the spatial layer, the classifying cocycle is the negative
of the primitive's spatial coboundary. If the face contains the apex,
only the term deleting the apex survives.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Braiding.Interval
open GeneralSphereT.SimplicialCochain
open GeneralSphereT.Transport.Prism (classifyingValue affineField)
open Braiding.Time.Join (readList readList_ofFn)

variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable (X : AbstractSimplicialComplex V) (n r : ℕ)

omit [LinearOrder V] [Fintype V] in
private theorem split_spatial (l : List V) :
    ((l.map Sum.inr : List (Fin 1 ⊕ V)).filterMap Sum.getLeft?) = [] ∧
    ((l.map Sum.inr : List (Fin 1 ⊕ V)).filterMap Sum.getRight?) = l := by
  induction l <;> simp_all

omit [LinearOrder V] [Fintype V] in
private theorem split_tip (l : List V) :
    ((Sum.inl 0 :: l.map Sum.inr : List (Fin 1 ⊕ V)).filterMap Sum.getLeft?) = [0] ∧
    ((Sum.inl 0 :: l.map Sum.inr : List (Fin 1 ⊕ V)).filterMap Sum.getRight?) = l := by
  simp only [List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl,
    (split_spatial l).1, (split_spatial l).2, and_self]

theorem apex_coordinate (c : V) (v : Cochain X n G) (σ : Simplex X (r+1))
    (e : Time.Emb (n+1) (r+2)) :
    let z := (Time.EM.toK G (n+1) (r+2)).symm (classifyingValue (affineField X n)
      (Fin.cons (0,c) (fun i => (-v,σ.val.orderEmbOfFin σ.property.2 i))))
    let u := List.ofFn (fun i => tip X r σ (e i))
    let a := u.filterMap Sum.getLeft?
    let b := u.filterMap Sum.getRight?
    (a = [] ∧ z.z e = -(readList X (n+1) (coboundary X n v) b)) ∨
      (a = [0] ∧ z.z e = -(readList X n v b)) := by
  let x : Fin (r+3) → Cochain X n G × V :=
    Fin.cons (0,c) (fun i => (-v,σ.val.orderEmbOfFin σ.property.2 i))
  let u := List.ofFn (fun i => tip X r σ (e i))
  let z := (Time.EM.toK G (n+1) (r+2)).symm (classifyingValue (affineField X n) x)
  have hz : z.z e = faceDelta X n (fun i => x (e i)) := classifying_coordinate X n x e
  by_cases he : e 0 = 0
  · right
    let k : Fin (n+1) → Fin (r+2) := fun i => Fin.predAbove 0 (e i.succ)
    have hk (i : Fin (n+1)) : e i.succ = (k i).succ := by
      symm
      apply Fin.succ_predAbove_zero
      rw [← he]
      exact e.injective.ne (Fin.succ_ne_zero i)
    let b := fun i => σ.val.orderEmbOfFin σ.property.2 (k i)
    have hu : u = Sum.inl 0 :: (List.ofFn b).map Sum.inr := by
      unfold u
      rw [List.ofFn_succ (f:=fun i => tip X r σ (e i)), he, List.map_ofFn]
      apply congrArg (List.cons (Sum.inl (0 : Fin 1)))
      apply congrArg List.ofFn
      funext i
      rw [hk]
      rfl
    have hx : (fun i => x (e i)) = Fin.cons (0,c) (fun i => (-v,b i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [he]
        rfl
      · rw [hk]
        rfl
    change u.filterMap Sum.getLeft? = [0] ∧ z.z e = -(readList X n v (u.filterMap Sum.getRight?))
    rw [hu, (split_tip _).1, (split_tip _).2, hz, hx, faceDelta_tip, readList_ofFn]
    exact ⟨rfl,rfl⟩
  · left
    let k : Fin (n+2) → Fin (r+2) := fun i => Fin.predAbove 0 (e i)
    have hk (i : Fin (n+2)) : e i = (k i).succ :=
      (Fin.succ_predAbove_zero (ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr he)
        (e.monotone (Fin.zero_le i))))).symm
    have hmono : Monotone k := by
      intro i j hij
      have h := e.monotone hij
      rw [hk, hk] at h
      exact Fin.succ_le_succ_iff.mp h
    let b := fun i => σ.val.orderEmbOfFin σ.property.2 (k i)
    have hb : Monotone b := (σ.val.orderEmbOfFin σ.property.2).monotone.comp hmono
    have hm : ∀ i, b i ∈ σ.val := fun i => σ.val.orderEmbOfFin_mem σ.property.2 (k i)
    have hu : u = (List.ofFn b).map Sum.inr := by
      unfold u
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rw [hk]
      rfl
    have hx : (fun i => x (e i)) = fun i => (-v,b i) := by
      funext i
      rw [hk]
      rfl
    change u.filterMap Sum.getLeft? = [] ∧
      z.z e = -(readList X (n+1) (coboundary X n v) (u.filterMap Sum.getRight?))
    rw [hu, (split_spatial _).1, (split_spatial _).2, hz, hx,
      faceDelta_bottom X n r v σ b hb hm, readList_ofFn]
    exact ⟨rfl,rfl⟩

#print axioms apex_coordinate

end Braiding.Interval
