import GraphIso.Valence.Bounded

/-! # Simple sections of rooted layer groups

With one root edge, the initial action is faithful on its endpoints.
Lee's bound on successive kernels then gives the same bound as for two
root edges.
-/

namespace Placement

open Equiv GraphIso GraphIso.Graph GraphIso.Groups GraphIso.Sims

variable {Δ N k r a b : ℕ} {G : GraphData} {roots : List ℕ} {lev : Array ℕ}

private theorem level_preserved {g : Perm (Fin N)} (hg : g ∈ AutR N G lev r)
    (x : Fin N) : get lev (g x) = get lev x := by
  rw [← act_of_lt g x.2, hg.2.1 x x.2]

private theorem outside_fixed {g : Perm (Fin N)} (hg : g ∈ AutR N G lev r)
    (x : Fin N) (hx : r < get lev x) : g x = x := by
  apply Fin.ext
  rw [← act_of_lt g x.2, hg.1 x x.2 hx]

private theorem small_support {p : Fin N → Prop} {xs : List ℕ}
    (sub : ∀ x, p x → x.val ∈ xs) (hk : xs.length.factorial ≤ k) :
    BoundedSections k (Perm {x : Fin N // p x}) := by
  classical
  apply boundedSections_card.mono
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Nat.factorial_le ?_).trans hk
  refine (Finset.card_le_card_of_injOn (fun y : Fin N => y.val)
    (t := xs.toFinset) ?_ (fun _ _ _ _ h => Fin.ext h)).trans (List.toFinset_card_le xs)
  intro x hx
  exact List.mem_toFinset.mpr (sub x (Finset.mem_filter.mp hx).2)

private def rootAction (N : ℕ) (G : GraphData) (lev : Array ℕ) :
    AutR N G lev 0 →* Perm {x : Fin N // get lev x = 0} where
  toFun g := g.val.subtypePerm fun x => by rw [level_preserved g.2 x]
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem rootBound (hl : IsLevels N G roots lev) (hr : roots.length.factorial ≤ k) :
    BoundedSections k (AutR N G lev 0) := by
  refine BoundedSections.of_injective ?_ (rootAction N G lev) ?_
  · exact small_support (fun x => (hl.zero_iff x x.2).mp) hr
  intro g h e
  refine Subtype.ext (Equiv.ext fun x => ?_)
  by_cases hx : get lev x = 0
  · exact congrArg (fun f : Perm {y : Fin N // get lev y = 0} => (f ⟨x,hx⟩).val) e
  · exact (outside_fixed g.2 x (Nat.pos_of_ne_zero hx)).trans
      (outside_fixed h.2 x (Nat.pos_of_ne_zero hx)).symm

/-- For a single root edge, the two endpoints contribute at most a factor of order two. -/
theorem boundedSections_edge (h : LayeredD Δ N G [a,b] lev)
    (hk₂ : 2 ≤ k) (hk : (Δ - 1).factorial ≤ k) (r : ℕ) :
    BoundedSections k (AutR N G lev r) := by
  induction r with
  | zero => exact rootBound h.levels hk₂
  | succ r ih =>
    exact BoundedSections.of_ker (Valence.resHom h r) (Valence.boundedSections_ker h hk r) ih

end Placement
