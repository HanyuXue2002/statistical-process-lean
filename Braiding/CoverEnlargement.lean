import Braiding.CoverCone
import Braiding.GoodCarrier
import Braiding.GeneralRegion
import Braiding.Completion

/-! Two realizations of the incidence data of a good cover. Completing vertex
sets controls injectivity. Completing face sets also distinguishes regions that
contain the endpoints of an edge but omit the edge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open CategoryTheory Opposite Simplicial HomologicalComplex
namespace Braiding.Cover
open GeneralSphereT.SimplicialCochain GeneralSphereT.Transport
open GeneralSphereT.Transport.Prism Braiding.RegionOrientation

variable {V W I : Type} [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W]
variable {X : AbstractSimplicialComplex V} {Y : AbstractSimplicialComplex W}
variable (D : Cover X I)

/-- A completed region is a full simplex on its allowed vertices. -/
def fullCover (Y : AbstractSimplicialComplex W) (P : I → W → Prop)
    (e : ∀ s : Finset W, s ∈ Y ↔ s.Nonempty ∧ ∃ i, ∀ w ∈ s, P i w) : Cover Y I where
  faces i := {s | s.Nonempty ∧ ∀ w ∈ s, P i w}
  sub i s h := (e s).mpr ⟨h.1,i,h.2⟩
  down i s hs t ht ne := ⟨ne,fun w hw => hs.2 w (ht hw)⟩
  covers s hs := by
    obtain ⟨ne,i,hi⟩ := (e s).mp hs
    exact ⟨i,ne,hi⟩

theorem quasi_full (hg : D.Good) (P : I → W → Prop)
    (e : ∀ s : Finset W, s ∈ Y ↔ s.Nonempty ∧ ∃ i, ∀ w ∈ s, P i w)
    (F : OrderedSimplicialMap X Y)
    (hf : ∀ i v, ({v} : Finset V) ∈ D.faces i → P i (F.toOrderEmbedding v))
    (hr : ∀ w, ∃ v, ∀ i, P i w → ({v} : Finset V) ∈ D.faces i) :
    QuasiIso (coneMap F) := by
  let B := fullCover Y P e
  apply quasi_relative
  refine Carried.comparison D.carried B.carried (D.fills hg) (B.fills_full ?_) ?_ _ ?_
  · intro i s hn h
    exact ⟨hn,fun w hw => (h w hw).2 w (Finset.mem_singleton_self _)⟩
  · intro x
    obtain ⟨v,hv⟩ := hr (x.val 0)
    refine ⟨orderedComplexVertex X v,fun i hi => ?_⟩
    change orderedSimplexSupport (OrderHom.const (Fin 1) v) ∈ D.faces i
    have eq : orderedSimplexSupport (OrderHom.const (Fin 1) v) = {v} := by
      ext w
      simp [orderedSimplexSupport]
    rw [eq]
    exact hv i (hi.2 _ ((mem_orderedSimplexSupport _ _).mpr ⟨0,rfl⟩))
  · intro n x i hx
    change orderedSimplexSupport (F.toOrderEmbedding.toOrderHom.comp x.val) ∈ B.faces i
    rw [orderedSimplexSupport_postcomp_embedding]
    refine ⟨(X.isRelLowerSet_faces x.property).1.map,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    exact hf i v (D.vertices hx v hv)

def vertexMap : OrderedSimplicialMap X D.completion where
  toOrderEmbedding := (OrderIso.refl V).toOrderEmbedding
  map_mem := by
    intro s hs
    change s.map (Function.Embedding.refl _) ∈ D.completion
    rw [Finset.map_refl]
    exact D.included hs

theorem vertex_quasi (hg : D.Good) : QuasiIso (coneMap D.vertexMap) :=
  D.quasi_full hg (fun i v => ({v} : Finset V) ∈ D.faces i) (fun _ => Iff.rfl)
    D.vertexMap (fun _ _ h => h) (fun v => ⟨v,fun _ h => h⟩)

@[instance_reducible] def faceOrder (X : AbstractSimplicialComplex V) : LinearOrder (NonemptySimplex X) :=
  LinearOrder.lift' (fun σ : NonemptySimplex X => toColex σ.val)
    ((toColex : Finset V ≃ Colex (Finset V)).injective.comp Subtype.val_injective)

attribute [local instance] faceOrder

def singleVertex (X : AbstractSimplicialComplex V) (v : V) : NonemptySimplex X :=
  ⟨{v}, X.singleton_mem v⟩

def flagMap : OrderedSimplicialMap X D.faceCompletion where
  toOrderEmbedding := by
    refine ⟨⟨singleVertex X, fun a b h => Finset.singleton_injective
      (congrArg (fun s : NonemptySimplex X => s.val) h)⟩,?_⟩
    intro a b
    exact Finset.Colex.singleton_le_singleton (a:=a) (b:=b)
  map_mem := by
    intro s hs
    obtain ⟨i,hi⟩ := D.covers s hs
    refine ⟨(X.isRelLowerSet_faces hs).1.map,i,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    exact D.vertices hi v hv

local instance bigVertices : Fintype (NonemptySimplex X) := Fintype.ofFinite _

theorem flag_quasi (hg : D.Good) : QuasiIso (coneMap D.flagMap) := by
  refine D.quasi_full hg (fun i w => w.val ∈ D.faces i) (fun _ => Iff.rfl)
    D.flagMap (fun _ _ h => h) ?_
  intro w
  obtain ⟨v,hv⟩ := (X.isRelLowerSet_faces w.property).1
  exact ⟨v,fun _ h => D.vertices h v hv⟩

end Braiding.Cover
