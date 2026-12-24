import Braiding.TimeMarkedTable
import Braiding.TimeChart
import Braiding.LinkRelative

/-!
# Relative detection from marked support exactness

The support lifts at each spatial degree are chosen as functions of whole
cochains. This choice ensures that the lift remains a local table, and its
vanishing on the marked faces is preserved by both descent steps.
-/
noncomputable section
namespace Braiding.Time.View
open GeneralSphereT.SimplicialCochain Descent Free

variable {V : Type} [LinearOrder V] [Fintype V] {C : Complex}
variable {R : View C V} {X : AbstractSimplicialComplex V}
variable {Q : Type} [AddCommGroup Q] {D : Set (Finset V)}

theorem Cut.marked_supports {s p : ℕ} (K : R.Cut s) (down : Down D)
    (H : Link.RelativeExact X Q D p) :
    (K.markedResets X Q D down).OnSupports p := by
  classical
  intro r hr f hf hclosed
  let P := (K.markedResets X Q D down).P (r+1)
  let I := Finset.univ.filter (fun i => P i f ≠ f)
  have stableF (x : Label C s) : f.val.val (K.keep I x) = f.val.val x := by
    apply K.fixed f.val I
    intro i hi
    have e : P i f = f := of_not_not (fun ne => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
    exact congrArg Subtype.val e
  have supp (x : Label C s) (σ : Simplex X (r+1)) (h : ¬ I ⊆ σ.val ∨ σ.val ∈ D) : f.val.val x σ = 0 := by
    rcases h with h|h
    case inr => exact f.property σ h x
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    have eq := (hf i).resolve_left (Finset.mem_filter.mp hi).2
    have he : f.val.val (K.keep (Finset.univ.erase i) x) = 0 :=
      congrFun (congrArg Subtype.val (congrArg Subtype.val eq)) x
    have sub : σ.val ⊆ Finset.univ.erase i :=
      fun a ha => Finset.mem_erase.mpr ⟨fun e => hn (e ▸ ha),Finset.mem_univ _⟩
    exact (f.val.property σ _ _ (K.invisible sub x)).symm.trans (by rw [he]; rfl)
  let range := Set.range f.val.val
  have lift : ∀ z : range, ∃ w : Cochain X r Q,
      (∀ τ : Simplex X r, (¬ I ⊆ τ.val ∨ τ.val ∈ D) → w τ = 0) ∧ coboundary X r w = z.val := by
    rintro ⟨_,x,rfl⟩
    exact H I r hr (f.val.val x) (supp x) (congrFun (congrArg Subtype.val (congrArg Subtype.val hclosed)) x)
  let y (x : Label C s) : range := ⟨f.val.val x,x,rfl⟩
  let g (x : Label C s) := (lift (y x)).choose
  have legal : g ∈ R.localGroup X Q r s := by
    intro τ x x' h
    by_cases e : I ⊆ τ.val
    · have hy : y x = y x' := by
        apply Subtype.ext
        exact ((stableF x).symm.trans (congrArg f.val.val ((K.same _ _ _).mp (h.mono e)))).trans
          (stableF x')
      exact congrArg (fun t => (lift t).choose τ) hy
    · exact ((lift (y x)).choose_spec.1 τ (.inl e)).trans
        ((lift (y x')).choose_spec.1 τ (.inl e)).symm
  have zero : (⟨g,legal⟩ : R.E X Q r s) ∈ R.markedGroup X Q D r s :=
    fun τ hτ x => (lift (y x)).choose_spec.1 τ (.inr hτ)
  exact ⟨⟨⟨g,legal⟩,zero⟩,Subtype.ext (Subtype.ext
    (funext (fun x => (lift (y x)).choose_spec.2)))⟩

theorem marked_space {p : ℕ} (down : Down D) (K : ∀ s, R.Cut s)
    (H : Link.RelativeExact X Q D p) : (R.marked X Q D down).SpatialExact p :=
  spatial_exact (fun s => (K s).markedResets X Q D down)
    (fun s => (K s).marked_supports down H)

/-- Simultaneous relative elimination for every time degree including zero. -/
theorem marked_primitive {r s p : ℕ} (down : Down D) (hD : ∃ a : V, ({a} : Finset V) ∈ D)
    (K : ∀ s, R.Cut s) (hc : Constants X Q) (H : Link.RelativeExact X Q D p)
    (ht : (R.tables X Q).TimeExact) (hr : r < p)
    (f : R.E X Q (r+1) s) (zero : ∀ σ : Simplex X (r+1), σ.val ∈ D → ∀ x, f.val x σ = 0)
    (hf : (R.tables X Q).h (r+1) s f = 0) (vf : (R.tables X Q).v (r+1) s f = 0) :
    ∃ a : R.E X Q r s, (∀ σ : Simplex X r, σ.val ∈ D → ∀ x, a.val x σ = 0) ∧
      (R.tables X Q).h r s a = f ∧ (R.tables X Q).v r s a = 0 := by
  obtain ⟨a,ha,va⟩ := (R.marked X Q D down).relative_primitive (marked_space down K H)
    (marked_time down ht) (marked_zero down hD hc) hr
    (⟨f,zero⟩ : R.Marked X Q D (r+1) s) (Subtype.ext hf) (Subtype.ext vf)
  exact ⟨a.val,a.property,congrArg Subtype.val ha,congrArg Subtype.val va⟩

/-- Vanishing of all j(v,z) on a marked face is exactly vanishing of the
resolved table on that face, including edges with different lifts of z. -/
theorem marked_endpoints {r : ℕ} (Z : AddSubgroup (C.W 0)) (hz : Z = (C.d 0).range)
    (f : R.E X Q r 0) (σ : Simplex X r) :
    (∀ x, ((R.tables X Q).v r 0 f).val x σ = 0) ↔
    ∀ v (z : Z), R.readZero X Q r f (v + z.val) σ - R.readZero X Q r f v σ = 0 := by
  subst Z
  have e := alt_zero_iff (C:=C) (fun v => f.val ((vertex C).symm v) σ)
  simp only [Equiv.symm_apply_apply] at e
  change (∀ x : Label C 1, alt (fun i => f.val (x.face i)) σ = 0) ↔ _
  simp only [alt, Finsupp.finsetSum_apply,Finsupp.smul_apply,sub_eq_zero]
  exact e

/-- Relative detection at a marked region. The resulting λ is a single
local table, normalized at zero and identically zero on every marked face. -/
theorem marked_detect {r : ℕ} (down : Down D) (hD : ∃ a : V, ({a} : Finset V) ∈ D)
    (K : ∀ s, R.Cut s) (hc : Constants X Q) (H : Link.RelativeExact X Q D (r+1))
    (ht : (R.tables X Q).TimeExact)
    (Z : AddSubgroup (C.W 0)) (hz : Z = (C.d 0).range)
    (N : ∀ k, Simplex X k → AddSubgroup (C.W 0))
    (hn : ∀ k (σ : Simplex X k) a b, R.sees 0 σ.val a b ↔ a-b ∈ N k σ)
    (j : C.W 0 → Z → Simplex X (r+1) → Q)
    (loc : Local Z (N (r+1)) j) (law : Law Z j)
    (conserves : ∀ v z, incidence X Q (r+1) (j v z) = 0)
    (zeroOn : ∀ v z (σ : Simplex X (r+1)), σ.val ∈ D → j v z σ = 0) :
    ∃ l : C.W 0 → Simplex X r → Q, Reads (N r) l ∧ l 0 = 0 ∧
      (∀ v (σ : Simplex X r), σ.val ∈ D → l v σ = 0) ∧
      ∀ v z, j v z + incidence X Q r (l v - l (v+z.val)) = 0 := by
  let A := R.chart X Q Z hz N hn
  let T := R.tables X Q
  obtain ⟨a,rfl⟩ := (A.mem_flows (r+1) j).mpr ⟨loc,law,conserves⟩
  have zero : ∀ σ : Simplex X (r+1), σ.val ∈ D →
      ∀ x, (T.v (r+1) 0 a.val).val x σ = 0 := by
    intro σ hσ
    exact (marked_endpoints Z hz a.val σ).mpr (fun v z => zeroOn v z σ hσ)
  obtain ⟨c,hcD,hc',vc⟩ := marked_primitive down hD K hc H ht (Nat.lt_succ_self r)
    (T.v (r+1) 0 a.val) zero a.property (T.vv _ _ _)
  obtain ⟨b,hb⟩ := marked_time down ht r 0 (⟨c,hcD⟩ : R.Marked X Q D r 1) (Subtype.ext vc)
  have hb' : T.v r 0 b.val = c := congrArg Subtype.val hb
  have he : T.v (r+1) 0 (a.val - T.h r 0 b.val) = 0 := by
    rw [map_sub, ← T.square, hb']
    exact sub_eq_zero.mpr hc'.symm
  refine ⟨fun v => A.table r b.val v - A.table r b.val 0, ?_, sub_self _, ?_, ?_⟩
  · intro σ u v h
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, A.locality r b.val σ u v h]
  · intro v σ hσ
    change b.val.val ((vertex C).symm v) σ - b.val.val ((vertex C).symm 0) σ = 0
    rw [b.property σ hσ, b.property σ hσ, sub_self]
  · intro v z
    have h := (A.endpoints _ _).mp he v z
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, A.space, A.space] at h
    change A.table (r+1) a.val (v+z.val) - A.table (r+1) a.val v +
      A.d r ((A.table r b.val v - A.table r b.val 0) -
        (A.table r b.val (v+z.val) - A.table r b.val 0)) = 0
    rw [sub_sub_sub_cancel_right, map_sub]
    calc
      _ = (A.table (r+1) a.val (v+z.val) - A.d r (A.table r b.val (v+z.val))) -
          (A.table (r+1) a.val v - A.d r (A.table r b.val v)) := by abel
      _ = 0 := sub_eq_zero.mpr h

end Braiding.Time.View

#print axioms Braiding.Time.View.marked_primitive
#print axioms Braiding.Time.View.marked_detect
