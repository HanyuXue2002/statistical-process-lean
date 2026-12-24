import Braiding.CoverChains

/-! An acyclic carrier comparison for two covers with the same nerve. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Simplicial
open GeneralSphereT.Transport.SpatialPair
namespace Braiding.Carried
variable {X Y : SSet.{0}} {I : Type}
variable {A : Family X I} {B : Family Y I} {n : ℕ}

structure Stage (A : Family X I) (B : Family Y I) (n : ℕ) where
  f : (C X).X n ⟶ (C Y).X n
  loc : Local A B f
  closed : ∀ z, Cycle Y n (f ((C X).d (n+1) n z))

def start (hr : Refines A B) : Stage A B 0 := by
  let u := desc X (B:=(C Y).X 0) fun x => gen Y (hr x).choose
  have he : u ≫ aug Y = aug X := by
    apply gen_ext
    intro x
    change aug Y (desc X _ (gen X x)) = _
    rw [desc_gen,aug_gen,aug_gen]
  refine ⟨u,on_gen _ _ _ ?_,fun z => ?_⟩
  · intro x
    unfold u
    rw [desc_gen]
    exact B.mono (hr x).choose_spec (B.mem _)
  · exact ConcreteCategory.congr_hom
      (show (C X).d 1 0 ≫ u ≫ aug Y = 0 by rw [he,d_aug]) z

theorem next_map (hr : Refines A B) (hf : Fills B) (p : Stage A B n) :
    ∃ v : Stage A B (n+1), v.f ≫ (C Y).d (n+1) n = (C X).d (n+1) n ≫ p.f := by
  obtain ⟨v,hv,e⟩ := lift A B hr hf ((C X).d (n+1) n ≫ p.f)
    (fun J z h => p.loc J _ (d_local A J z h)) p.closed
  refine ⟨⟨v,hv,fun z => ?_⟩,e⟩
  exact ConcreteCategory.congr_hom
    (show (C X).d (n+2) (n+1) ≫ v ≫ (C Y).d (n+1) n = 0 by rw [e,d_comp_d_assoc,zero_comp]) z

variable (hr : Refines A B) (hf : Fills B)
def stage (hr : Refines A B) (hf : Fills B) : (n : ℕ) → Stage A B n :=
  Nat.rec (motive:=fun n => Stage A B n) (start hr) (fun _ p => (next_map hr hf p).choose)

def build (hr : Refines A B) (hf : Fills B) : C X ⟶ C Y where
  f i := (stage hr hf i).f
  comm' i j h := by
    obtain rfl : i = j+1 := h.symm
    exact (next_map hr hf (stage hr hf j)).choose_spec

theorem build_aug : (build hr hf).f 0 ≫ aug Y = aug X := by
  apply gen_ext
  intro x
  change aug Y (desc X (B:=(C Y).X 0) (fun x => gen Y (hr x).choose) (gen X x)) = _
  rw [desc_gen,aug_gen,aug_gen]

variable (A) (f : C X ⟶ C X)
structure Residual (A : Family X I) (f : C X ⟶ C X) (n : ℕ) where
  r : (C X).X n ⟶ (C X).X n
  loc : Local A A r
  cyc : ∀ z, Cycle X n (r z)
  bd : (C X).d (n+1) n ≫ r = (C X).d (n+1) n ≫ f.f n



theorem Residual.fill {A : Family X I} {f : C X ⟶ C X} (p : Residual A f n) (h : Fills A) :
    ∃ v : (C X).X n ⟶ (C X).X (n+1), Local A A v ∧ v ≫ (C X).d (n+1) n = p.r :=
  lift A A (fun x => ⟨x,Set.Subset.rfl⟩) h p.r p.loc p.cyc

def residual (h : Fills A) (hl : ∀ i, Local A A (f.f i)) (ha : f.f 0 ≫ aug X = 0) :
    (i : ℕ) → Residual A f i :=
  Nat.rec (motive:=fun i => Residual A f i)
    ⟨f.f 0,hl 0,fun z => ConcreteCategory.congr_hom ha z,rfl⟩ fun i p => by
    let t := (p.fill h).choose
    have ht : t ≫ (C X).d (i+1) i = p.r := (p.fill h).choose_spec.2
    refine ⟨f.f (i+1) - (C X).d (i+1) i ≫ t,fun J z hz => ?_,fun z => ?_,?_⟩
    · exact Submodule.sub_mem _ (hl _ J z hz) ((p.fill h).choose_spec.1 J _ (d_local A J z hz))
    · exact ConcreteCategory.congr_hom
        (show (f.f (i+1) - (C X).d (i+1) i ≫ t) ≫ (C X).d (i+1) i = 0 by
          rw [Preadditive.sub_comp,Category.assoc,ht,p.bd,f.comm,sub_self]) z
    · rw [Preadditive.comp_sub,d_comp_d_assoc,zero_comp,sub_zero]

def null (h : Fills A) (hl : ∀ i, Local A A (f.f i)) (ha : f.f 0 ≫ aug X = 0) :
    Homotopy f 0 := by
  let t (i : ℕ) := ((residual A f h hl ha i).fill h).choose
  let u (i j : ℕ) : (C X).X i ⟶ (C X).X j :=
    if e : i+1 = j then e ▸ t i else 0
  have ev (i) : u i (i+1) = t i := dite_eq_left rfl
  have he (i) : t i ≫ (C X).d (i+1) i = (residual A f h hl ha i).r :=
    ((residual A f h hl ha i).fill h).choose_spec.2
  refine ⟨u,fun i j hn => dite_eq_right hn,fun i => ?_⟩
  rw [Homotopy.prevD_chainComplex,ev,he,zero_f,add_zero]
  cases i with
  | zero => rw [Homotopy.dNext_zero_chainComplex,zero_add]; rfl
  | succ i =>
    rw [Homotopy.dNext_succ_chainComplex,ev]
    change _ = _ + (f.f (i+1) - (C X).d (i+1) i ≫ t i)
    rw [add_sub_cancel]

def toId (h : Fills A) (hl : ∀ i, Local A A (f.f i)) (ha : f.f 0 ≫ aug X = aug X) :
    Homotopy f (𝟙 _) :=
  Homotopy.equivSubZero.symm (null A (f - 𝟙 _) h
    (fun i J z hz => Submodule.sub_mem _ (hl i J z hz) hz)
    (by change (f.f 0 - 𝟙 _) ≫ aug X = 0; rw [Preadditive.sub_comp,ha,Category.id_comp,sub_self]))

theorem comparison (A : Family X I) (B : Family Y I)
    (h : Fills A) (k : Fills B) (r : Refines B A) (g : X ⟶ Y)
    (hg : ∀ {i} (x : X _⦋i⦌), A.tags x ⊆ B.tags (g.app _ x)) :
    QuasiIso (SSet.chainComplexMap g Z) := by
  let u := SSet.chainComplexMap g Z
  have hl (i) : Local A B (u.f i) := by
    apply on_gen
    intro x
    unfold u
    rw [map_gen]
    exact B.mono (hg x) (B.mem _)
  have ha : u.f 0 ≫ aug Y = aug X := by
    apply gen_ext
    intro x
    change aug Y ((SSet.chainComplexMap g Z).f 0 (gen X x)) = _
    rw [map_gen,aug_gen,aug_gen]
  let e : HomotopyEquiv (C X) (C Y) :=
    ⟨u,build r h,
    toId A _ h (fun i J z hz => (stage r h i).loc J _ (hl i J z hz))
      (by rw [comp_f,Category.assoc,build_aug,ha]),
    toId B _ k (fun i J z hz => hl i J _ ((stage r h i).loc J z hz))
      (by rw [comp_f,Category.assoc,ha,build_aug])⟩
  change QuasiIso e.hom
  exact e.quasiIso_hom

end Braiding.Carried
