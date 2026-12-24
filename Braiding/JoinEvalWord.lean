import Braiding.TimeEM
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn

/-! Evaluation of a simplicial cochain on a list of vertices. The vertices
need not be distinct and may have any type. The test for validity uses
ordered faces, with a default zero on malformed input. -/
noncomputable section
namespace Braiding.Time.Join

variable {T T' V G Q : Type} [AddCommGroup G] [AddCommGroup Q] {q p : ℕ}

theorem subword {m n : ℕ} (w : Fin n → T) (e : Fin m ↪o Fin n) :
    (List.ofFn (fun i => w (e i))).Sublist (List.ofFn w) := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let u : Fin (List.ofFn (fun i => w (e i))).length → Fin (List.ofFn w).length :=
    fun i => Fin.cast List.length_ofFn.symm (e (Fin.cast List.length_ofFn i))
  refine ⟨OrderEmbedding.ofMapLEIff u ?_,?_⟩
  · intro i j
    simp [u]
  · intro i
    change _ = (List.ofFn w).get (u i)
    simp [u,List.get_eq_getElem]
    apply congrArg (fun j => w (e j))
    ext
    simp

def word {n : ℕ} (xs : List T) (h : xs.length = n) (i : Fin n) : T :=
  xs.get (Fin.cast h.symm i)

theorem word_spec {n : ℕ} (xs : List T) (h : xs.length = n) :
    List.ofFn (word xs h) = xs := by
  subst n
  exact List.ofFn_get xs

def probe (ν : EM G q p → Q) (f : Emb q p → G) : Q := by
  classical
  exact if h : ∀ e : Emb (q+1) p, alt (fun i => f ((del i).trans e)) = 0
    then ν ⟨f,h⟩ else 0

theorem probe_spec (ν : EM G q p → Q) (z : EM G q p) : probe ν z.z = ν z := by
  unfold probe
  rw [dite_eq_left z.closed]

def evaluate (F : List T → G) (ν : EM G q p → Q) (xs : List T) : Q :=
  if h : xs.length = p+1 then
    probe ν (fun e => F (List.ofFn (fun i => word xs h (e i)))) else 0

theorem evaluate_word (F : List T → G) (ν : EM G q p → Q) (w : Fin (p+1) → T) :
    evaluate F ν (List.ofFn w) = probe ν (fun e => F (List.ofFn (fun i => w (e i)))) := by
  have he : word (List.ofFn w) List.length_ofFn = w :=
    List.ofFn_injective (word_spec _ _)
  unfold evaluate
  rw [dite_eq_left List.length_ofFn, he]

theorem evaluate_ofFn (F : List T → G) (ν : EM G q p → Q) (w : Fin (p+1) → T)
    (z : EM G q p) (hz : ∀ e : Emb q p, z.z e = F (List.ofFn (fun i => w (e i)))) :
    evaluate F ν (List.ofFn w) = ν z := by
  rw [evaluate_word, ← probe_spec ν z, funext hz]

theorem evaluate_map (F : List T → G) (F' : List T' → G) (ν : EM G q p → Q)
    (u : T → T') (xs : List T)
    (h : ∀ a : List T, a.Sublist xs → a.length = q+1 → F a = F' (a.map u)) :
    evaluate F ν xs = evaluate F' ν (xs.map u) := by
  by_cases hl : xs.length = p+1
  · let w := word xs hl
    have hw : List.ofFn w = xs := word_spec xs hl
    rw [← hw, List.map_ofFn, evaluate_word, evaluate_word]
    apply congrArg (probe ν)
    funext e
    have he := h _ (show (List.ofFn (fun i => w (e i))).Sublist xs by
      rw [← hw]; exact subword w e) List.length_ofFn
    rw [List.map_ofFn] at he
    exact he
  · simp [evaluate,hl]

def merged (t : List T) (v : List V) : List (T ⊕ V) :=
  t.map Sum.inl ++ v.map Sum.inr

def splitValue (A : List T → List V → G) (xs : List (T ⊕ V)) : G :=
  A (xs.filterMap Sum.getLeft?) (xs.filterMap Sum.getRight?)

omit [AddCommGroup G] in
@[simp] theorem splitValue_merged (A : List T → List V → G) (t : List T) (v : List V) :
    splitValue A (merged t v) = A t v := by
  have le : ((merged t v).filterMap Sum.getLeft?) = t := by
    induction t with
    | nil =>
      simp only [merged,List.map_nil,List.nil_append]
      induction v <;> simp_all
    | cons a t ih =>
      simp only [merged, List.map_cons, List.cons_append, List.filterMap_cons,
        Sum.getLeft?_inl] at *
      exact congrArg (a :: ·) ih
  have ri : ((merged t v).filterMap Sum.getRight?) = v := by
    clear le
    induction t with
    | nil =>
      simp only [merged,List.map_nil,List.nil_append]
      induction v <;> simp_all
    | cons a t ih =>
      simp only [merged, List.map_cons, List.cons_append, List.filterMap_cons,
        Sum.getRight?_inl] at *
      exact ih
  rw [splitValue,le,ri]

theorem sub_merged {t : List T} {v : List V} {xs : List (T ⊕ V)}
    (h : xs.Sublist (merged t v)) :
    ∃ a : List T, a.Sublist t ∧ ∃ b : List V, b.Sublist v ∧ xs = merged a b := by
  obtain ⟨_,_,rfl,ht,hv⟩ := List.sublist_append_iff.mp h
  obtain ⟨a,ha,rfl⟩ := List.sublist_map_iff.mp ht
  obtain ⟨b,hb,rfl⟩ := List.sublist_map_iff.mp hv
  exact ⟨a,ha,b,hb,rfl⟩

def eval (A : List T → List V → G) (ν : EM G q p → Q) (t : List T) (v : List V) : Q :=
  evaluate (splitValue A) ν (merged t v)

theorem eval_ofFn (A : List T → List V → G) (ν : EM G q p → Q) (t : List T)
    (v : List V) (w : Fin (p+1) → T ⊕ V) (hw : t.map Sum.inl ++ v.map Sum.inr = List.ofFn w)
    (z : EM G q p) (hz : ∀ e : Emb q p, z.z e =
      A ((List.ofFn (fun i => w (e i))).filterMap Sum.getLeft?)
        ((List.ofFn (fun i => w (e i))).filterMap Sum.getRight?)) :
    eval A ν t v = ν z := by
  rw [eval, merged, hw]
  exact evaluate_ofFn (splitValue A) ν w z hz

theorem eval_congr (A : List T → List V → G) (A' : List T' → List V → G)
    (ν : EM G q p → Q) (u : T → T') (t : List T) (v : List V)
    (h : ∀ a : List T, a.Sublist t → ∀ b : List V, b.Sublist v →
      a.length + b.length = q+1 → A a b = A' (a.map u) b) :
    eval A ν t v = eval A' ν (t.map u) v := by
  have m (a : List T) (b : List V) :
      (merged a b).map (Sum.map u id) = merged (a.map u) b := by
    simp [merged,List.map_map,Function.comp_def]
  rw [eval,eval,← m]
  apply evaluate_map
  intro xs hx hl
  obtain ⟨a,ha,b,hb,rfl⟩ := sub_merged hx
  rw [m, splitValue_merged, splitValue_merged]
  exact h a ha b hb (by simpa [merged] using hl)

end Braiding.Time.Join
