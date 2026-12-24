import Braiding.JoinRead
import Braiding.TimeFreeEndpoints
import Braiding.TimeCone

/-! Assemble a field on the ordered join by reading each time face as a
cochain on its complementary spatial face. The two augmented endpoints
are the common spatial curvature and the top time cocycle. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport.Prism
namespace Braiding.Time.Join
open Ladder
variable {V G : Type} [LinearOrder V] [Fintype V] [AddCommGroup G]
variable {X : AbstractSimplicialComplex V} {r n s k : ℕ}

section
variable (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G]

def readPoint : (∀ k, (Ladder.model X G 0).W (k+1) →+ G)
  | 0 => AddMonoidHom.id G
  | _+1 => 0

def readAux : (∀ k n, List V → (Ladder.model X G n).W k →+ G)
  | 0, n, v => listHom X n v
  | k+1, 0, _ => readPoint X G k
  | k+1, n+1, v => readAux k n v

def readAt (n k : ℕ) := readAux X G k n

theorem readAt_zero (n : ℕ) (v : List V) : readAt X G n 0 v = listHom X n v := rfl

theorem readAt_local : (∀ n k {I : Finset V} {v : List V}, v.toFinset ⊆ I →
    ∀ a b, Ladder.see X G n k I a b → readAt X G n k v a = readAt X G n k v b)
  | n, 0, _, _, hv, a, b, h => by
    exact readList_local (f := Ladder.read X G n a) (g := Ladder.read X G n b) h hv
  | 0, k+1, _, _, _, a, b, h => congrArg (readAt X G 0 (k+1) _) h
  | n+1, k+1, _, _, hv, a, b, h => by
    exact readAt_local n k hv a b h

theorem readAt_top : (∀ n a, readAt X G n (n+1) [] a = (Ladder.top X G n).iso a)
  | 0, _ => rfl
  | n+1, a => readAt_top n a

theorem readAt_D (σ : Simplex X r) {v : List V} (hv : v.Sublist (spatialVertices X r σ)) :
    (∀ n k, k + v.length = n+1 → ∀ a,
    D (fun l => readAt X G n (k+1) l a) v =
      readAt X G n k v ((Ladder.model X G n).d k a))
  | 0, 0, h, a => by
    obtain ⟨b,rfl⟩ := asFn v (show v.length = 1 by omega)
    have sub := sublist_subset σ hv
    rw [List.ofFn_succ,List.ofFn_zero] at sub ⊢
    have hb : ({b 0} : Finset V) ⊆ σ.val := by simpa using sub
    have hm : ({b 0} : Finset V) ∈ X :=
      (X.isRelLowerSet_faces σ.property.1).2 hb (Finset.singleton_nonempty _)
    change (a : G) - 0 = readList X 0 (constantCochain X (a : G)) [b 0]
    rw [sub_zero]
    unfold readList
    rw [dite_eq_left (by simpa using hm)]
    rfl
  | 0, k+1, h, a => by
    have he : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    rw [D]
    change 0 = readAt X G 0 (k+1) [] 0
    rw [map_zero]
  | n+1, 0, h, a => by
    exact readList_D σ hv (show v.length = n+2 by omega) (Ladder.read X G n a)
  | n+1, k+1, h, a => by
    exact readAt_D σ hv n k (by omega) a

end

private def timeList (p : Σ k, Emb k s) : List (Fin (s+1)) := List.ofFn (fun i => p.2 i)

private theorem timeList_injective : Function.Injective (timeList (s := s)) := by
  rintro ⟨k,e⟩ ⟨j,u⟩ h
  have hl := congrArg List.length h
  simp only [timeList,List.length_ofFn,Nat.succ.injEq] at hl
  subst j
  change List.ofFn (fun i => e i) = List.ofFn (fun i => u i) at h
  have he : e = u := by
    ext i : 1
    exact congrFun (List.ofFn_injective h) i
  rw [he]

private theorem time_cases {t : List (Fin (s+1))} (ht : t.Sublist (List.ofFn id)) :
    t = [] ∨ ∃ k, ∃ e : Emb k s, t = List.ofFn (fun i => e i) := by
  have sorted : (List.ofFn (id : Fin (s+1) → Fin (s+1))).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr fun _ _ h => h
  cases h : t.length with
  | zero => exact Or.inl (List.length_eq_zero_iff.mp h)
  | succ k =>
    obtain ⟨f,rfl⟩ := asFn t h
    have hf : StrictMono f := fun _ _ hij => List.pairwise_ofFn.mp (sorted.sublist ht) hij
    exact Or.inr ⟨k,OrderEmbedding.ofStrictMono f hf,rfl⟩

/-- Spatial cochain at a time vertex. -/
def atVertex (x : Label (model X G n) s) (j : Fin (s+1)) : Cochain X n G :=
  read X G n (x.atFace 0 (ConeIndex.vertex j))

/-- The two ends of every time edge have identical spatial coboundary. -/
theorem vertex_d (x : Label (model X G n) s) (e : Emb 0 s) :
    coboundary X n (read X G n (x.atFace 0 e)) = coboundary X n (atVertex x 0) := by
  have hz (a : Free.Based 0 s) : a.val = ConeIndex.vertex 0 := by
    ext i : 1
    rw [show i = 0 by omega, a.property]
    rfl
  by_cases h : e 0 = 0
  · rw [show e = ConeIndex.vertex 0 from hz ⟨e,h⟩]
    rfl
  · let a := Free.cone e h
    have he : x.atFace 0 e = (model X G n).d 0 (x.atFace 1 a.val) +
        x.atFace 0 (ConeIndex.vertex 0) := by
      have ha := Free.at_opposite x a
      rw [show Free.opposite a.val = e from Free.opposite_cone e h, Free.fromCone] at ha
      simp [alt, Free.coordinates] at ha
      rw [hz (Free.side a 0)] at ha
      exact ha
    rw [he]
    change coboundary X n ((tail X G n).map (x.atFace 1 a.val) + atVertex x 0) = _
    rw [map_add]
    exact (congrArg (· + coboundary X n (atVertex x 0))
      ((tail X G n).upper (x.atFace 1 a.val))).trans (zero_add _)

/-- The join field, extended by zero on unordered nonempty time lists. -/
def field (x : Label (model X G n) s) (t : List (Fin (s+1))) (v : List V) : G :=
  if t = [] then -readList X (n+1) (coboundary X n (atVertex x 0)) v
  else Function.extend timeList
    (fun p : Σ k, Emb k s => orient p.1 • readAt X G n p.1 v (x.atFace p.1 p.2)) 0 t

theorem field_empty (x : Label (model X G n) s) (v : List V) :
    field x [] v = -readList X (n+1) (coboundary X n (atVertex x 0)) v := by
  simp only [field, ite_true]

theorem field_emb (x : Label (model X G n) s) (e : Emb k s) (v : List V) :
    field x (List.ofFn (fun i => e i)) v = orient k • readAt X G n k v (x.atFace k e) := by
  have hn : List.ofFn (fun i => e i) ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  rw [field, ite_eq_right hn]
  exact timeList_injective.extend_apply
    (fun p : Σ k, Emb k s => orient p.1 • readAt X G n p.1 v (x.atFace p.1 p.2)) 0 ⟨k,e⟩

theorem field_singleton (x : Label (model X G n) s) (j : Fin (s+1)) (v : List V) :
    field x [j] v = -readList X n (atVertex x j) v := by
  have h := field_emb x (ConeIndex.vertex j) v
  rw [List.ofFn_succ, List.ofFn_zero, orient, neg_one_zsmul] at h
  exact h

theorem field_base (x : Label (model X G n) 0) (v : List V) :
    let a := read X G n (Free.vertex (model X G n) x)
    (field x [] v = -readList X (n+1) (coboundary X n a) v) ∧
      (field x [0] v = -readList X n a v) := by
  have eq : (ConeIndex.vertex (0 : Fin 1)) = (Free.idFace 0).val := by
    ext i : 1
    change (0 : Fin 1) = i
    omega
  have ha : atVertex x 0 = read X G n (Free.vertex (model X G n) x) := by
    unfold atVertex
    rw [eq]
    rfl
  dsimp only
  rw [field_empty,field_singleton,ha]
  exact ⟨rfl,rfl⟩

theorem field_top (x : Label (model X G n) s) (e : Emb (n+1) s) :
    field x (List.ofFn (fun i => e i)) [] = orient (n+1) • ((top X G n).get x).z e := by
  exact (field_emb x e []).trans (congrArg (orient (n+1) • ·)
    (readAt_top X G n (x.atFace (n+1) e)))

theorem field_local {x y : Label (model X G n) s} (σ : Simplex X r)
    (h : (view X G n).Same σ.val x y) {t : List (Fin (s+1))} {v : List V}
    (ht : t.Sublist (List.ofFn id)) (hv : v.Sublist (spatialVertices X r σ)) :
    field x t v = field y t v := by
  rcases time_cases ht with rfl|⟨k,e,rfl⟩
  · rw [field_empty,field_empty]
    apply congrArg Neg.neg
    apply readList_local _ (sublist_subset σ hv)
    exact deriv X G (n+1) 0 σ.val _ _ (h 0 (ConeIndex.vertex 0))
  · rw [field_emb,field_emb,readAt_local X G n k (sublist_subset σ hv) _ _ (h k e)]

theorem field_face (x : Label (model X G n) (s+1)) (i : Fin (s+2))
    {t : List (Fin (s+1))} (ht : t.Sublist (List.ofFn id)) (v : List V) :
    field x (t.map (del i)) v = field (x.face i) t v := by
  rcases time_cases ht with rfl|⟨k,e,rfl⟩
  · rw [List.map_nil,field_empty,field_empty]
    have h : coboundary X n (atVertex (x.face i) 0) = coboundary X n (atVertex x 0) :=
      vertex_d x ((ConeIndex.vertex 0).trans (del i))
    rw [h]
  · rw [List.map_ofFn]
    change field x (List.ofFn (fun j => e.trans (del i) j)) v = _
    rw [field_emb,field_emb]
    rfl

private theorem mixed_sign (k : ℕ) (a : G) :
    orient k • a + (-1:ℤ)^(k+2) • (orient (k+1) • a) = 0 := by
  rw [show orient (k+1) = (-1:ℤ)^(k+1) * orient k by rfl, ← mul_zsmul, pow_succ (-1:ℤ) (k+1), mul_neg_one, neg_mul,
      ← mul_assoc, ← mul_pow, neg_zsmul]
  simp

private theorem field_D (x : Label (model X G n) s) (e : Emb (k+1) s) (v : List V) :
    D (fun l => field x l v) (List.ofFn (fun i => e i)) =
      orient k • readAt X G n k v ((model X G n).d k (x.atFace (k+1) e)) := by
  rw [D_ofFn,x.compat,map_alt]
  have h (i : Fin (k+2)) :
      field x (List.ofFn (fun j => e (i.succAbove j))) v =
        orient k • readAt X G n k v (x.atFace k ((del i).trans e)) :=
    field_emb x ((del i).trans e) v
  simp only [h,alt,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

omit [LinearOrder V] [Fintype V] in
private theorem neg_D (f : List V → G) (v : List V) :
    D (fun l => -f l) v = -D f v := by
  simpa only [neg_one_zsmul] using D_smul (-1) f v

/-- The time boundary, the spatial coboundary and the two augmentations
fit together as an ordinary cocycle on every join. -/
theorem field_good (x : Label (model X G n) s) (σ : Simplex X r) :
    Good (n+1) (field x) (List.ofFn id) (spatialVertices X r σ) := by
  intro t ht v hv len
  rcases time_cases ht with rfl|⟨k,e,rfl⟩
  · simp only [List.length_nil] at len
    have hlen : v.length = n+1+2 := by omega
    simp only [D, List.length_nil, pow_zero, one_zsmul, zero_add, field_empty]
    rw [neg_D, readList_D σ hv hlen, coboundary_coboundary, readList_zero, neg_zero]
  · rw [List.length_ofFn] at len ⊢
    cases k with
    | zero =>
      have hlen : v.length = n+2 := by omega
      rw [List.ofFn_succ,List.ofFn_zero,D,D,sub_zero,field_empty]
      simp only [field_singleton]
      rw [neg_D,readList_D σ hv hlen]
      have he : coboundary X n (atVertex x (e 0)) = coboundary X n (atVertex x 0) :=
        vertex_d x (ConeIndex.vertex (e 0))
      rw [he]
      simp
    | succ k =>
      have hlen : k + v.length = n+1 := by omega
      rw [field_D]
      simp only [field_emb]
      rw [D_smul, readAt_D X G σ hv n k hlen]
      exact mixed_sign k _

end Braiding.Time.Join
