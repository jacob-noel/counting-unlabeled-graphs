import GraphIso.Graph.Components

/-! # Levels from a root edge

An isomorphism carrying the roots into the roots cannot increase the
distance to the root set. This compares different choices of roots in
one graph and different labelings of a rooted graph.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

variable {Δ N : ℕ} {G H : GraphData} {p : Perm (Fin N)} {a b a' b' : ℕ}
  {roots roots' : List ℕ} {lev lev' : Array ℕ}

private theorem level_bound (hg : G.ValidD Δ N)
    (g : IsLevels N G roots lev) (h : IsLevels N H roots' lev')
    (iso : IsIso N G H p) (send : ∀ u < N, u ∈ roots → act p u ∈ roots') :
    ∀ u < N, get lev' (act p u) ≤ get lev u := by
  intro u hu
  induction atLevel : get lev u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · have root := send u hu ((g.zero_iff u hu).mp atLevel)
      exact ((h.zero_iff _ (act_lt p hu)).mpr root).le
    rcases Nat.lt_or_ge k N with lt | high
    · obtain ⟨v,edge,step⟩ := g.wit u hu (by omega) (by omega)
      have hv := hg.lt _ _ edge
      have earlier := ih (get lev v) (by omega) v hv rfl
      have bound := h.adj_le _ _ ((iso u v hu hv).mpr edge)
      omega
    · exact (h.le _ (act_lt p hu)).trans high

/-- Root-preserving graph isomorphisms preserve the computed distances,
including the value N for vertices out of reach. -/
theorem levels_iso (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) (iso : IsIso N G H p)
    (send : ∀ u < N, act p u ∈ roots' ↔ u ∈ roots) :
    ∀ u < N, get (levels N H roots') (act p u) = get (levels N G roots) u := by
  have g := levels_spec (roots := roots) hg
  have h := levels_spec (roots := roots') hh
  intro u hu
  refine le_antisymm (level_bound hg g h iso (fun v hv => (send v hv).mpr) u hu) ?_
  have back (v) (hv : v < N) (r : v ∈ roots') : act p⁻¹ v ∈ roots := by
    apply (send _ (act_lt _ hv)).mp
    rwa [act_act_inv]
  have bound := level_bound hh h g iso.inv back _ (act_lt p hu)
  rwa [act_inv_act] at bound

/-- The endpoints of the root edge may be exchanged. -/
theorem edge_levels (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) (iso : IsIso N G H p)
    (sends : SendsEdge N a b a' b' p) :
    ∀ u < N, get (levels N H [a',b']) (act p u) = get (levels N G [a,b]) u := by
  apply levels_iso hg hh iso
  intro u _
  rcases sends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [(act_injective p).eq_iff]
  · simp [(act_injective p).eq_iff,or_comm]

/-- Starting from one endpoint, adding the other as a root can only
decrease the level. -/
theorem edge_layered_of_reach (hg : G.ValidD Δ N) (hd : 2 ≤ Δ) (hab : Adj G a b)
    (reach : ∀ u < N, Reach G a u) :
    LayeredD Δ N G [a,b] (levels N G [a,b]) := by
  have h := levels_spec (roots := [a,b]) hg
  have ha := hg.lt_left hab
  have hb := hg.lt _ _ hab
  refine ⟨hg,h,?_,?_,hd⟩
  · intro u hu
    have bound := level_bound hg (levels_spec (roots := [a]) hg) h (isIso_one N G)
      (fun v _ hv => by simp only [List.mem_singleton] at hv; simp [hv]) u hu
    rw [act_one] at bound
    exact bound.trans_lt ((lev_lt_iff_reach hg ha hu).mpr (reach u hu))
  · intro u hu zero
    have root := (h.zero_iff _ hu).mp zero
    simp at root
    rcases root with rfl|rfl
    · exact ⟨_,hab,(h.zero_iff _ hb).mpr (by simp)⟩
    · exact ⟨_,hg.symm _ _ hab,(h.zero_iff _ ha).mpr (by simp)⟩

/-- Every edge of a connected graph gives a valid starting layer. -/
theorem edge_layered (hg : G.ValidD Δ N) (hc : Conn N G) (hd : 2 ≤ Δ) (hab : Adj G a b) :
    LayeredD Δ N G [a,b] (levels N G [a,b]) := by
  apply edge_layered_of_reach hg hd hab
  have pos : 0 < N := Nat.zero_lt_of_lt (hg.lt_left hab)
  have fromZero (v) (hv : v < N) : Reach G 0 v :=
    (lev_lt_iff_reach hg pos hv).mp (hc v hv)
  exact fun v hv => ((fromZero a (hg.lt_left hab)).symm hg).trans (fromZero v hv)

end Placement

#print axioms Placement.edge_levels
#print axioms Placement.edge_layered
