import Braiding.JoinEval

/-! Endpoint evaluations of a join. The terminal face is all time.
The vertex face has exactly one initial time vertex. -/

noncomputable section
namespace Braiding.Time.Join

variable {V G Q : Type} [AddCommGroup G] [AddCommGroup Q] {q p : ℕ}

theorem eval_terminal (A : List (Fin (p+1)) → List V → G)
    (ν : EM G q p → Q) (z : EM G q p)
    (h : ∀ e : Emb q p, A (List.ofFn fun i => e i) [] = z.z e) :
    eval A ν (List.ofFn id) [] = ν z := by
  refine eval_ofFn A ν _ _ Sum.inl ?_ z ?_
  · simp [List.map_ofFn,Function.comp_def]
  · intro e
    have eq : List.ofFn (fun i => (Sum.inl (e i) : Fin (p+1) ⊕ V)) =
        merged (List.ofFn fun i => e i) [] := by
      simp [merged,List.map_ofFn,Function.comp_def]
    change z.z e = splitValue A _
    rw [eq,splitValue_merged,h]

def vertexWord (b : Fin (p+1) → V) : Fin (p+2) → Fin 1 ⊕ V :=
  Fin.cons (Sum.inl 0) (fun i => Sum.inr (b i))

@[simp] theorem vertexWord_zero (b : Fin (p+1) → V) :
    vertexWord b 0 = Sum.inl 0 := by simp [vertexWord]

@[simp] theorem vertexWord_succ (b : Fin (p+1) → V) (i : Fin (p+1)) :
    vertexWord b i.succ = Sum.inr (b i) := by simp [vertexWord]

theorem eval_vertex (A : List (Fin 1) → List V → G) (ν : EM G q (p+1) → Q)
    (b : Fin (p+1) → V) (z : EM G q (p+1))
    (h : ∀ e : Emb q (p+1), z.z e =
      A ((List.ofFn (fun i => vertexWord b (e i))).filterMap Sum.getLeft?)
        ((List.ofFn (fun i => vertexWord b (e i))).filterMap Sum.getRight?)) :
    eval A ν (List.ofFn id) (List.ofFn b) = ν z := by
  refine eval_ofFn A ν _ _ (vertexWord b) ?_ z h
  rw [List.ofFn_succ (f:=vertexWord b)]
  simp [List.ofFn_succ,List.map_ofFn,Function.comp_def]

end Braiding.Time.Join

#print axioms Braiding.Time.Join.eval_terminal
#print axioms Braiding.Time.Join.eval_vertex
