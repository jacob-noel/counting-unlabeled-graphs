import SingleRoot

/-! # Starting a layer computation at one edge

The initial automorphism group acts only on the two endpoints.
The transposition used here is the same executable permutation as in
Lee's layer programs.
-/

namespace Placement

open Equiv GraphIso GraphIso.Graph GraphIso.Sims

variable {Δ N a b u v : ℕ} {G H : GraphData} {lev : Array ℕ}

/-- The initial generator list for the undirected edge with endpoints `a` and `b`. -/
def rootGens (N a b : ℕ) : GensData := [swapData N a b]

private theorem root_iff (h : LayeredD Δ N G [a,b] lev) (hu : u < N) :
    get lev u = 0 ↔ u = a ∨ u = b := by
  simp [h.levels.zero_iff u hu]

/-- Each root has another root as a neighbour, so the initial graph
has exactly the edges between distinct roots. -/
private theorem edge_zero_iff (h : LayeredD Δ N G [a,b] lev) (hu : u < N) (hv : v < N) :
    EdgeR G lev 0 u v ↔ get lev u = 0 ∧ get lev v = 0 ∧ u ≠ v := by
  constructor
  · rintro ⟨e,lu,lv,_⟩
    exact ⟨Nat.eq_zero_of_le_zero lu,Nat.eq_zero_of_le_zero lv,
      fun eq => h.valid.irrefl u (eq ▸ e)⟩
  · rintro ⟨lu,lv,ne⟩
    obtain ⟨w,adj,lw⟩ := h.rootNb u hu lu
    have uw : u ≠ w := fun eq => h.valid.irrefl u (eq ▸ adj)
    have eu := (root_iff h hu).mp lu
    have ev := (root_iff h hv).mp lv
    have ew := (root_iff h (h.valid.lt u w adj)).mp lw
    have eq : w = v := by grind
    exact ⟨eq ▸ adj,lu.le,lv.le,Or.inr (Or.inr ⟨lu,lv⟩)⟩

/-- Any two such graphs have the same initial labelled prefix. -/
theorem root_prefix (h : LayeredD Δ N G [a,b] lev) (h' : LayeredD Δ N H [a,b] lev) :
    ∀ u v, u < N → v < N → (EdgeR G lev 0 u v ↔ EdgeR H lev 0 u v) :=
  fun _ _ hu hv => (edge_zero_iff h hu hv).trans (edge_zero_iff h' hu hv).symm

private theorem root_swap_mem (h : LayeredD Δ N G [a,b] lev) (ha : a < N) (hb : b < N) :
    swap (⟨a,ha⟩ : Fin N) ⟨b,hb⟩ ∈ AutR N G lev 0 := by
  let σ := swap (⟨a,ha⟩ : Fin N) ⟨b,hb⟩
  have la := (root_iff h ha).mpr (Or.inl rfl)
  have lb := (root_iff h hb).mpr (Or.inr rfl)
  have level (x : ℕ) : get lev (act σ x) = get lev x := by
    simp only [σ,act_swap_eq]
    split_ifs <;> grind
  refine ⟨fun x _ hx => ?_,fun x _ => level x,fun x y hx hy => ?_⟩
  · simp only [act_swap_eq]
    split_ifs <;> grind
  · rw [edge_zero_iff h (act_lt σ hx) (act_lt σ hy),edge_zero_iff h hx hy,
      level,level,(act_injective σ).ne_iff]

private theorem root_cases (h : LayeredD Δ N G [a,b] lev)
    (ha : a < N) (hb : b < N) (hab : a ≠ b) {g : Perm (Fin N)}
    (hg : g ∈ AutR N G lev 0) : g = 1 ∨ g = swap ⟨a,ha⟩ ⟨b,hb⟩ := by
  have image (x : ℕ) (hx : x < N) (endpt : x = a ∨ x = b) :
      act g x = a ∨ act g x = b := by
    rw [← root_iff h (act_lt g hx),hg.2.1 x hx]
    exact (root_iff h hx).mpr endpt
  have action (x : ℕ) (hx : x < N) :
      act g x = if x = a then act g a else if x = b then act g b else x := by
    split_ifs with ea eb
    · rw [ea]
    · rw [eb]
    · exact hg.1 x hx (Nat.pos_of_ne_zero (fun hz => ((root_iff h hx).mp hz).elim ea eb))
  have ia := image a ha (Or.inl rfl)
  have ib := image b hb (Or.inr rfl)
  have ne := (act_injective g).ne hab
  rcases ia with ea | ea
  · have eb : act g b = b := by grind
    left
    apply perm_eq_of_act
    intro x hx
    rw [action x hx,ea,eb,act_one]
    split_ifs <;> grind
  · have eb : act g b = a := by grind
    right
    exact perm_eq_of_act fun x hx => by rw [action x hx,ea,eb,act_swap_eq]

theorem rootGens_spec (h : LayeredD Δ N G [a,b] lev)
    (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    GensData.AllValid N (rootGens N a b) ∧
      GensData.denote N (rootGens N a b) = AutR N G lev 0 := by
  constructor
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact valid_swapData ha hb
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,hg,rfl⟩
    obtain rfl := List.mem_singleton.mp hg
    rw [denote_swapData ha hb]
    exact root_swap_mem h ha hb
  · intro g hg
    rcases root_cases h ha hb hab hg with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨_,List.mem_cons_self,denote_swapData ha hb⟩

end Placement
