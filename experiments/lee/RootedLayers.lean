import AlignedStep
import RootGenerators

/-! # Iterating the canonical layer step

The state contains the current labeling of the whole graph and a
generating list for its exposed prefix. A step first chooses the
placement, then lifts the stabilizer of the chosen attachment word
in the new coordinates. No group is supplied between steps.
-/

namespace Placement.Rooted

open GraphIso GraphIso.Graph Equiv

structure State where
  graph : GraphData
  gens : GensData

def initial (N a b : ℕ) (G : GraphData) : State := ⟨G,rootGens N a b⟩

def step (s : Stage) (x : State) : State :=
  ⟨s.placed x.gens x.graph, s.nextGenerators x.gens x.graph⟩

def layers (N Δ : ℕ) (lev : Array ℕ) (a b : ℕ) (G : GraphData) : ℕ → State
  | 0 => initial N a b G
  | r+1 => step ⟨N,Δ,lev,r⟩ (layers N Δ lev a b G r)

/-- The original endpoints remain the roots, with either orientation.
The permutation witnesses that the entire graph has only been relabeled. -/
structure Correct (s : Stage) (a b : ℕ) (G : GraphData) (x : State) : Prop where
  layered : LayeredD s.Δ s.N x.graph [a,b] s.lev
  valid : x.gens.AllValid s.N
  group : x.gens.denote s.N = s.group x.graph
  represents : ∃ t, Aligned s.N s.lev x.graph G t

variable {s : Stage} {a b N Δ : ℕ} {G H : GraphData} {lev : Array ℕ} {x y : State}

theorem Correct.next (h : Correct s a b G x) :
    Correct {s with r := s.r+1} a b G (step s x) := by
  obtain ⟨t,iso⟩ := h.represents
  have gen := Stage.nextGenerators_spec h.layered h.group
  exact ⟨Stage.placed_layered h.layered h.group,gen.1,gen.2,
    ⟨_,(Stage.aligns h.layered h.group).trans iso⟩⟩

theorem layers_correct (hg : LayeredD Δ N G [a,b] lev) (ha : a < N) (hb : b < N) (ne : a ≠ b)
    (r : ℕ) : Correct ⟨N,Δ,lev,r⟩ a b G (layers N Δ lev a b G r) := by
  induction r with
  | zero =>
    obtain ⟨good,group⟩ := rootGens_spec hg ha hb ne
    exact ⟨hg,good,group,⟨1,Aligned.refl _ _ _⟩⟩
  | succ r ih => exact ih.next

theorem Correct.compare (left : Correct s a b G x) (right : Correct s a b H y)
    {p : Perm (Fin s.N)} (iso : Aligned s.N s.lev G H p) (same : s.Prefix x.graph y.graph) :
    Stage.Prefix {s with r := s.r+1} (step s x).graph (step s y).graph := by
  obtain ⟨_,l⟩ := left.represents
  obtain ⟨_,r⟩ := right.represents
  exact Stage.advance_same left.layered right.layered left.group right.group same
    ((l.trans iso).trans r.symm)

theorem layers_same (hg : LayeredD Δ N G [a,b] lev) (hh : LayeredD Δ N H [a,b] lev)
    (ha : a < N) (hb : b < N) (ne : a ≠ b) {p : Perm (Fin N)} (iso : Aligned N lev G H p)
    (r : ℕ) : Stage.Prefix ⟨N,Δ,lev,r⟩ (layers N Δ lev a b G r).graph
      (layers N Δ lev a b H r).graph := by
  induction r with
  | zero => exact root_prefix hg hh
  | succ r same =>
    exact (layers_correct hg ha hb ne r).compare (layers_correct hh ha hb ne r) iso same

def form (N Δ : ℕ) (lev : Array ℕ) (a b : ℕ) (G : GraphData) : GraphData :=
  (layers N Δ lev a b G N).graph

/-- After N steps all edges are exposed. Equality is at the level
of adjacency matrices and is independent of the order of every list. -/
theorem form_same (hg : LayeredD Δ N G [a,b] lev) (hh : LayeredD Δ N H [a,b] lev)
    (ha : a < N) (hb : b < N) (ne : a ≠ b) {p : Perm (Fin N)} (iso : Aligned N lev G H p)
    {u v : ℕ} (hu : u < N) (hv : v < N) :
    Adj (form N Δ lev a b G) u v ↔ Adj (form N Δ lev a b H) u v :=
  (layers_same hg hh ha hb ne iso N).finish (layers_correct hg ha hb ne N).layered rfl hu hv

end Placement.Rooted

#print axioms Placement.Rooted.layers_correct
#print axioms Placement.Rooted.form_same
