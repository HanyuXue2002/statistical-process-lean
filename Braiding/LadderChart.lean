import Braiding.LadderCaps
import Braiding.TimeChart
import Braiding.LinkConstants

/-! The chart of local flows on X. In the code n is the degree of v,
so the paper's q is n+1. Closed labels are literally the kernel of d. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Braiding.Time.Ladder
open GeneralSphereT.SimplicialCochain Descent Link

variable {V : Type} [LinearOrder V] [Fintype V] {X : AbstractSimplicialComplex V}
variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q] {d n : ℕ}

abbrev closed (X : AbstractSimplicialComplex V) (G : Type) [AddCommGroup G] (n : ℕ) :=
  (coboundary (G:=G) X n).toAddMonoidHom.ker

theorem endpoints (h : ReducedLinks X G d) (hn : n < d) :
    closed X G n = ((model X G n).d 0).range := by
  ext x
  constructor
  · intro hx
    change coboundary X n x = 0 at hx
    cases n with
    | zero =>
      obtain ⟨g,hg⟩ := constants_of_links (vanishing_of_reduced h) hn x hx
      exact ⟨g,hg⟩
    | succ m =>
      obtain ⟨w,_,hw⟩ := supported_exact_of_links d (vanishing_of_reduced h) hn
        ∅ m (Nat.lt_succ_self _) x (by simp) hx
      exact ⟨w,hw⟩
  · rintro ⟨u,rfl⟩
    exact (tail X G n).upper u

def chart (Q : Type) [AddCommGroup Q] (h : ReducedLinks X G d) (hn : n < d) :
    Chart ((view X G n).tables X Q) (closed X G n) (Simplex X) Q :=
  (view X G n).chart X Q (closed X G n) (endpoints h hn)
    (invisible X G n) (invisible_iff X G n)

def augment (G : Type) [AddCommGroup G] (n : ℕ)
    (h : ReducedLinks X Q d) (hd : 0 < d) :
    Augmentation ((view X G n).tables X Q) (EM.base G Q (n+1)) := by
  let a := (distinct_of_reduced h hd).choose
  have hab : ∃ b, a ≠ b := (distinct_of_reduced h hd).choose_spec
  exact (common X G n).augmentation (caps X G n).cut
    (constants_of_links (vanishing_of_reduced h) hd) hab.choose_spec

theorem space (G : Type) [AddCommGroup G] (n : ℕ) {p : ℕ}
    (h : ReducedLinks X Q d) (hp : p < d) :
    ((view X G n).tables X Q).SpatialExact p :=
  View.spatial (caps X G n).cut (supported_exact_of_links d (vanishing_of_reduced h) hp)

abbrev Classes (Q : Type) [AddCommGroup Q] (h : ReducedLinks X G d)
    (hn : n < d) (r : ℕ) := (chart Q h hn).FlowQuotient r

theorem solutions (h : ReducedLinks X G d) (hn : n < d) (p : ℕ)
    (j : Cochain X n G → closed X G n → Simplex X p → Q) :
    j ∈ (chart Q h hn).flows p ↔ Local (closed X G n) (invisible X G n p) j ∧
      Law (closed X G n) j ∧ ∀ v z, View.incidence X Q p (j v z) = 0 :=
  (chart Q h hn).mem_flows p j

theorem decorations (h : ReducedLinks X G d) (hn : n < d) (r : ℕ)
    (j : (chart Q h hn).flows (r+1)) :
    j ∈ (chart Q h hn).decorations r ↔
    ∃ l : Cochain X n G → Simplex X r → Q,
      Reads (invisible X G n r) l ∧ l 0 = 0 ∧
      ∀ v z, j.val v z = View.incidence X Q r (l v - l (v+z.val)) :=
  (chart Q h hn).mem_decorations r j

end Braiding.Time.Ladder
