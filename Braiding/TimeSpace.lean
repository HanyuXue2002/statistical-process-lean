import Braiding.TimeTable

/-! Spatial descent for the actual groups of local time tables. Each vertex
reset deletes all independent coordinates whose support contains that vertex.
A pure summand can be lifted on the ordinary simplicial cochain complex. -/
noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain Descent
variable {V : Type} [LinearOrder V] [Fintype V]
variable {C : Complex} {X : AbstractSimplicialComplex V} {Q : Type} [AddCommGroup Q] {R : View C V}

structure Cut (R : View C V) (s : ℕ) where
  keep : Finset V → Label C s → Label C s
  full : ∀ x, keep Finset.univ x = x
  inter : ∀ I J x, keep I (keep J x) = keep (I ∩ J) x
  same : ∀ I x y, R.Same I x y ↔ keep I x = keep I y

namespace Cut
variable {s : ℕ} (K : R.Cut s)


theorem stable {I} {x y : Label C s} (h : R.Same I x y) (J) :
    R.Same I (K.keep J x) (K.keep J y) := by
  rw [K.same,K.inter,K.inter,Finset.inter_comm,← K.inter,← K.inter,(K.same I x y).mp h]

theorem invisible {I J : Finset V} (h : I ⊆ J) (x : Label C s) :
    R.Same I (K.keep J x) x := by
  rw [K.same,K.inter,Finset.inter_eq_left.mpr h]

variable (X Q)
def resets : Resets (R.tables X Q) s V where
  P r v :=
    { toFun := fun f => ⟨fun x => f.val (K.keep (Finset.univ.erase v) x),
        fun σ _ _ h => f.property σ _ _ (K.stable h _)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commute _ i j f := Subtype.ext (funext (fun x => by
    change f.val (K.keep (Finset.univ.erase j) (K.keep (Finset.univ.erase i) x)) =
      f.val (K.keep (Finset.univ.erase i) (K.keep (Finset.univ.erase j) x))
    rw [K.inter,K.inter,Finset.inter_comm]))
  reset _ i f := Subtype.ext (funext (fun x => by
    change f.val (K.keep (Finset.univ.erase i) (K.keep (Finset.univ.erase i) x)) = f.val (K.keep (Finset.univ.erase i) x)
    rw [K.inter,Finset.inter_self]))
  space _ _ _ := rfl

variable {X Q} {r : ℕ}

theorem fixed (f : R.E X Q r s) (I : Finset V)
    (h : ∀ v, v ∉ I → (K.resets X Q).P r v f = f) (x : Label C s) :
    f.val (K.keep I x) = f.val x := by
  suffices aux : ∀ J : Finset V, (∀ i ∈ J, i ∉ I) →
      f.val (K.keep (Finset.univ \ J) x) = f.val x by
    simpa using aux (Finset.univ \ I) (by simp)
  intro J
  induction J using Finset.induction_on with
  | empty => simp [K.full]
  | @insert i J _ ih =>
    intro u
    have eq : Finset.univ \ insert i J = (Finset.univ.erase i) ∩ (Finset.univ \ J) := by
      ext v
      simp [not_or]
    rw [eq,← K.inter]
    exact (congrFun (congrArg Subtype.val (h i (u _ (Finset.mem_insert_self _ _)))) _).trans
      (ih fun _ hv => u _ (Finset.mem_insert_of_mem hv))

theorem supports {p : ℕ} (H : Link.SupportedExact X Q p) :
    (K.resets X Q).OnSupports p := by
  classical
  intro r hr f hf hclosed
  let P := (K.resets X Q).P (r+1)
  let I := Finset.univ.filter (fun i => P i f ≠ f)
  have stableF (x : Label C s) : f.val (K.keep I x) = f.val x := by
    apply K.fixed
    intro i hi
    exact of_not_not (fun ne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  have supp (x : Label C s) (σ : Simplex X (r+1)) (h : ¬ I ⊆ σ.val) : f.val x σ = 0 := by
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    have eq := (hf i).resolve_left (Finset.mem_filter.mp hi).2
    have he : f.val (K.keep (Finset.univ.erase i) x) = 0 :=
      congrFun (congrArg Subtype.val eq) x
    have sub : σ.val ⊆ Finset.univ.erase i :=
      fun a ha => Finset.mem_erase.mpr ⟨fun e => hn (e ▸ ha),Finset.mem_univ _⟩
    exact (f.property σ _ _ (K.invisible sub x)).symm.trans (by rw [he]; rfl)
  let range := Set.range f.val
  have lift : ∀ z : range, ∃ w : Cochain X r Q,
      (∀ τ : Simplex X r, ¬ I ⊆ τ.val → w τ = 0) ∧ coboundary X r w = z.val := by
    rintro ⟨_,x,rfl⟩
    exact H I r hr (f.val x) (supp x) (congrFun (congrArg Subtype.val hclosed) x)
  let y (x : Label C s) : range := ⟨f.val x,x,rfl⟩
  refine ⟨⟨fun x => (lift (y x)).choose,?_⟩,?_⟩
  · intro τ x x' h
    by_cases e : I ⊆ τ.val
    · have hy : y x = y x' := by
        apply Subtype.ext
        exact ((stableF x).symm.trans (congrArg f.val ((K.same _ _ _).mp (h.mono e)))).trans
          (stableF x')
      exact congrArg (fun t => (lift t).choose τ) hy
    · exact ((lift _).choose_spec.1 τ e).trans ((lift _).choose_spec.1 τ e).symm
  · exact Subtype.ext (funext (fun x => (lift (y x)).choose_spec.2))

end Cut

theorem spatial (K : ∀ s, R.Cut s) {p : ℕ} (H : Link.SupportedExact X Q p) :
    (R.tables X Q).SpatialExact p :=
  spatial_exact (fun s => (K s).resets X Q) (fun s => (K s).supports H)

end Braiding.Time.View
