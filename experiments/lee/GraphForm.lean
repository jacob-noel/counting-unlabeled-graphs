import ConnectedForm
import ComponentForm
import GraphIso.Graph.SimpleGraph

/-! # Canonical representatives for graphs of bounded degree

The same algorithm works for arbitrary components, including repetitions,
and for the empty graph. The last two lemmas express its specification
in mathlib's graph language.
-/

namespace Placement

open GraphIso GraphIso.Graph Equiv

def graphForm (Δ N : ℕ) (G : GraphData) : GraphData :=
  componentForm (connectedForm Δ) N G

variable {Δ N : ℕ} {G H : GraphData} {p : Perm (Fin N)}

theorem connected_spec (hd : 2 ≤ Δ) : ConnectedCanonical Δ (connectedForm Δ) where
  sound := fun h c => connected_sound hd h c
  invariant := fun h g c d iso => connected_same hd h g c d iso

theorem graph_sound (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) :
    (graphForm Δ N G).ValidD Δ N ∧ ∃ t, IsIso N G (graphForm Δ N G) t := by
  obtain ⟨good,M,size,_,iso⟩ := componentForm_sound (connected_spec hd) hg
  obtain rfl : M = N := size.symm.trans hg.size
  exact ⟨good,iso⟩

theorem graph_same (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    (iso : IsIso N G H p) : graphForm Δ N G = graphForm Δ N H :=
  componentForm_invariant (connected_spec hd) hg hh iso

theorem graph_eq_iff (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) :
    graphForm Δ N G = graphForm Δ N H ↔ ∃ t, IsIso N G H t := by
  constructor
  · intro eq
    obtain ⟨t,left⟩ := (graph_sound hd hg).2
    obtain ⟨u,right⟩ := (graph_sound hd hh).2
    rw [eq] at left
    exact ⟨_,left.comp right.inv⟩
  · rintro ⟨_,iso⟩
    exact graph_same hd hg hh iso

section Simple

variable {X Y : SimpleGraph (Fin N)} [DecidableRel X.Adj] [DecidableRel Y.Adj]

def simpleForm (Δ : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : SimpleGraph (Fin N) :=
  (graphForm Δ N (GraphData.ofSimpleGraph G)).toSimpleGraph N

theorem simple_sound (hd : 2 ≤ Δ) (hx : ∀ v, X.degree v ≤ Δ) :
    Nonempty (X ≃g simpleForm Δ X) := by
  have hg := valid_ofSimpleGraph hx
  obtain ⟨good,iso⟩ := graph_sound hd hg
  have e := (nonempty_iso_iff hg good).mpr iso
  rwa [toSimpleGraph_ofSimpleGraph] at e

theorem simple_same (hd : 2 ≤ Δ) (hx : ∀ v, X.degree v ≤ Δ) (hy : ∀ v, Y.degree v ≤ Δ)
    (iso : Nonempty (X ≃g Y)) : simpleForm Δ X = simpleForm Δ Y := by
  have hg := valid_ofSimpleGraph hx
  have hh := valid_ofSimpleGraph hy
  have e := nonempty_iso_iff hg hh
  rw [toSimpleGraph_ofSimpleGraph,toSimpleGraph_ofSimpleGraph] at e
  unfold simpleForm
  rw [(graph_eq_iff hd hg hh).mpr (e.mp iso)]

end Simple
end Placement

#print axioms Placement.graph_eq_iff
#print axioms Placement.simple_sound
#print axioms Placement.simple_same
