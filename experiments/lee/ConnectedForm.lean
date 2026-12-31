import RootedForm
import CanonicalRows

/-! # Forgetting the root edge

All oriented edges are tried. The list of edgeForms may contain ties,
but the least adjacency table is uniquely determined.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

def edgeForms (Δ N : ℕ) (G : GraphData) : List GraphData :=
  (edgesB N G).map fun (a,b) => standard N (Rooted.edgeForm Δ N G a b)

def connectedForm (Δ N : ℕ) (G : GraphData) : GraphData :=
  if N ≤ 1 then standard N G
  else ((edgeForms Δ N G).argmin Array.toList).getD #[]

variable {Δ N : ℕ} {G H K : GraphData} {p : Perm (Fin N)}

theorem candidate_spec (hg : G.ValidD Δ N) (hc : Conn N G) (hd : 2 ≤ Δ)
    (mem : K ∈ edgeForms Δ N G) : K.ValidD Δ N ∧ ∃ t, IsIso N G K t := by
  obtain ⟨⟨a,b⟩,edge,rfl⟩ := List.mem_map.mp mem
  obtain ⟨valid,t,iso⟩ := Rooted.edge_spec hg hc hd (mem_edgesB.mp edge).2
  exact ⟨standard_valid valid,_,iso.comp (standard_iso valid)⟩

theorem edgeForms_preserved (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    (hc : Conn N G) (hc' : Conn N H) (hd : 2 ≤ Δ) (iso : IsIso N G H p)
    (mem : K ∈ edgeForms Δ N G) : K ∈ edgeForms Δ N H := by
  obtain ⟨⟨a,b⟩,edge,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ha,e⟩ := mem_edgesB.mp edge
  have e' := (iso _ _ ha (hg.lt _ _ e)).mpr e
  refine List.mem_map.mpr ⟨(act p a,act p b),mem_edgesB.mpr ⟨act_lt p ha,e'⟩,?_⟩
  exact (standard_eq (Rooted.edge_spec hg hc hd e).1 (Rooted.edge_spec hh hc' hd e').1
    (fun _ _ hu hv => Rooted.edge_same hg hh hc hc' hd e e' iso (.inl ⟨rfl,rfl⟩) hu hv)).symm

private theorem least (hg : G.ValidD Δ N) (hc : Conn N G) (hn : 1 < N) :
    connectedForm Δ N G ∈ edgeForms Δ N G ∧
      ∀ K ∈ edgeForms Δ N G, (connectedForm Δ N G).toList ≤ K.toList := by
  have nonempty : edgeForms Δ N G ≠ [] := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (nbrs_zero_ne_nil hg hc hn)
    have mem : (0,v) ∈ edgesB N G := mem_edgesB.mpr ⟨by omega,hv⟩
    intro eq
    have empty : edgesB N G = [] := List.map_eq_nil_iff.mp eq
    rw [empty] at mem
    exact List.not_mem_nil mem
  simp only [connectedForm,ite_eq_right (Nat.not_le.mpr hn)]
  cases e : (edgeForms Δ N G).argmin Array.toList with
  | none => exact (nonempty (List.argmin_eq_none.mp e)).elim
  | some c =>
    have mem : c ∈ (edgeForms Δ N G).argmin Array.toList := e
    exact ⟨List.argmin_mem mem,fun _ h => le_of_not_gt (List.not_lt_of_mem_argmin h mem)⟩

theorem connected_sound (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) (hc : Conn N G) :
    (connectedForm Δ N G).ValidD Δ N ∧ GIso G (connectedForm Δ N G) := by
  by_cases small : N ≤ 1
  · rw [connectedForm,ite_eq_left small]
    exact ⟨standard_valid hg,N,hg.size,(standard_valid hg).size,1,standard_iso hg⟩
  obtain ⟨valid,t,iso⟩ := candidate_spec hg hc hd (least hg hc (by omega)).1
  exact ⟨valid,N,hg.size,valid.size,t,iso⟩

theorem connected_same (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    (hc : Conn N G) (hc' : Conn N H) (iso : IsIso N G H p) :
    connectedForm Δ N G = connectedForm Δ N H := by
  by_cases small : N ≤ 1
  · simp only [connectedForm,ite_eq_left small]
    exact standard_small hg hh small
  obtain ⟨l,low⟩ := least hg hc (by omega)
  obtain ⟨r,high⟩ := least hh hc' (by omega)
  apply Array.toList_inj.mp
  exact le_antisymm (low _ (edgeForms_preserved hh hg hc' hc hd iso.inv r))
    (high _ (edgeForms_preserved hg hh hc hc' hd iso l))

end Placement

#print axioms Placement.connected_sound
#print axioms Placement.connected_same
