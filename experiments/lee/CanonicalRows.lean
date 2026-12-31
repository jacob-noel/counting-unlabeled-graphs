import GraphIso.Graph.Components

/-! # Canonical adjacency lists

Once vertex labels agree, sorting each row removes the remaining
dependence on the order in which neighbours were listed.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims

def standard (N : ℕ) (G : GraphData) : GraphData :=
  ((List.range N).map fun u => (nbrs G u).insertionSort (· ≤ ·)).toArray

variable {Δ N u v : ℕ} {G H : GraphData}

private theorem row_perm (hg : G.ValidD Δ N) (u : ℕ) :
    (nbrs (standard N G) u).Perm (nbrs G u) := by
  by_cases h : u < N
  · have row : nbrs (standard N G) u = (nbrs G u).insertionSort (· ≤ ·) := by
      simp [standard,nbrs,Array.getD_eq_getD_getElem?,h]
    rw [row]
    exact List.perm_insertionSort _ _
  · have size : (standard N G).size = N := by simp [standard]
    rw [nbrs_of_ge (size.le.trans (Nat.le_of_not_lt h)),
      nbrs_of_ge (hg.size.le.trans (Nat.le_of_not_lt h))]

theorem standard_adj (hg : G.ValidD Δ N) : Adj (standard N G) u v ↔ Adj G u v :=
  (row_perm hg u).mem_iff

theorem standard_valid (hg : G.ValidD Δ N) : (standard N G).ValidD Δ N where
  size := by simp [standard]
  lt u v h := hg.lt u v ((standard_adj hg).mp h)
  nodup u := (row_perm hg u).nodup_iff.mpr (hg.nodup u)
  symm u v h := (standard_adj hg).mpr (hg.symm u v ((standard_adj hg).mp h))
  irrefl u h := hg.irrefl u ((standard_adj hg).mp h)
  deg u := (row_perm hg u).length_eq.le.trans (hg.deg u)

theorem standard_iso (hg : G.ValidD Δ N) : IsIso N G (standard N G) 1 := by
  intro u v _ _
  rw [act_one,act_one]
  exact standard_adj hg

theorem standard_eq (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    (same : ∀ u v, u < N → v < N → (Adj G u v ↔ Adj H u v)) :
    standard N G = standard N H := by
  apply congrArg List.toArray
  apply List.map_congr_left
  intro u hu
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
    (List.pairwise_insertionSort _ _)
  refine (List.perm_insertionSort _ _).trans
    (List.Perm.trans ?_ (List.perm_insertionSort _ _).symm)
  apply (List.perm_ext_iff_of_nodup (hg.nodup u) (hh.nodup u)).mpr
  intro v
  have at_v := same u v (List.mem_range.mp hu)
  exact ⟨fun h => (at_v (hg.lt u v h)).mp h,fun h => (at_v (hh.lt u v h)).mpr h⟩

theorem standard_small (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) (h : N ≤ 1) :
    standard N G = standard N H := by
  apply standard_eq hg hh
  intro u v hu hv
  have eq : v = u := by omega
  rw [eq]
  exact iff_of_false (hg.irrefl u) (hh.irrefl u)

end Placement
