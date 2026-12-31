import StageOrder

/-! # Putting the level sets in common coordinates

Sort the input labels by level. Reading the labels in this order gives
a permutation from the new positions back to the original vertices.
The resulting array of levels depends only on their multiplicities.
-/

namespace Placement

open Equiv GraphIso GraphIso.Graph GraphIso.Sims

/-- Vertex labels in nondecreasing order of their levels. -/
def levelOrder (N : ℕ) (lev : Array ℕ) : List ℕ :=
  (List.range N).insertionSort (fun x y => get lev x ≤ get lev y)

/-- Forward entries are input labels, inverse entries are their positions. -/
def levelSort (N : ℕ) (lev : Array ℕ) : PermData :=
  GraphIso.Graph.PermData.ofFun N (fun i => (levelOrder N lev).getD i 0)
    (fun v => (levelOrder N lev).idxOf v)

def sortedLevels (N : ℕ) (lev : Array ℕ) : Array ℕ :=
  ((levelOrder N lev).map (get lev)).toArray

variable {N a b u : ℕ} {lev lev' : Array ℕ}

theorem levelOrder_perm (N : ℕ) (lev : Array ℕ) :
    (levelOrder N lev).Perm (List.range N) :=
  List.perm_insertionSort _ _

theorem levelOrder_length (N : ℕ) (lev : Array ℕ) : (levelOrder N lev).length = N :=
  (levelOrder_perm N lev).length_eq.trans List.length_range

theorem sorted_size (N : ℕ) (lev : Array ℕ) : (sortedLevels N lev).size = N := by
  simp [sortedLevels,levelOrder_length]

private theorem level_pair (N : ℕ) (lev : Array ℕ) :
    InvPair N (fun i => (levelOrder N lev).getD i 0) (fun v => (levelOrder N lev).idxOf v) := by
  have p := levelOrder_perm N lev
  have lt {i : ℕ} (hi : i < N) : i < (levelOrder N lev).length := by
    rwa [levelOrder_length]
  have mem {v : ℕ} (hv : v < N) : v ∈ levelOrder N lev :=
    p.mem_iff.mpr (List.mem_range.mpr hv)
  refine ⟨fun i hi => List.mem_range.mp (p.mem_iff.mp (getD_mem (lt hi))),
    fun v hv => ?_,fun i hi => ?_,fun v hv => getD_idxOf (mem hv)⟩
  · exact (List.idxOf_lt_length_of_mem (mem hv)).trans_eq (levelOrder_length N lev)
  · have nd := p.nodup_iff.mpr List.nodup_range
    rw [List.getD_eq_getElem _ _ (lt hi),nd.idxOf_getElem _ (lt hi)]

theorem levelSort_valid (N : ℕ) (lev : Array ℕ) : (levelSort N lev).Valid N :=
  valid_ofFun (level_pair N lev)

theorem sorted_get (lev : Array ℕ) (hu : u < N) :
    get (sortedLevels N lev) u = get lev (act ((levelSort N lev).denote N) u) := by
  have lt : u < (levelOrder N lev).length := by rwa [levelOrder_length]
  rw [sortedLevels,get_list_toArray _ _ _ lt,levelSort,act_denote_ofFun (level_pair N lev) hu]

private theorem sorted_pairwise (N : ℕ) (lev : Array ℕ) :
    ((levelOrder N lev).map (get lev)).Pairwise (· ≤ ·) := by
  rw [levelOrder,List.map_insertionSort _ (· ≤ ·) _ _ (fun _ _ _ _ => Iff.rfl)]
  exact List.pairwise_insertionSort _ _

private theorem permutes_range (p : Perm (Fin N)) :
    ((List.range N).map (act p)).Perm (List.range N) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.map (act_injective p))
    List.nodup_range).mpr
  intro v
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact act_lt p (List.mem_range.mp hu)
  · exact fun hv => ⟨act p⁻¹ v,List.mem_range.mpr (act_lt p⁻¹ hv),act_act_inv p v⟩

/-- A level-preserving bijection gives identical arrays after sorting. -/
theorem sorted_same (p : Perm (Fin N)) (level : ∀ v < N, get lev' (act p v) = get lev v) :
    sortedLevels N lev = sortedLevels N lev' := by
  apply congrArg List.toArray
  apply List.Perm.eq_of_pairwise' (sorted_pairwise N lev) (sorted_pairwise N lev')
  have perm := (permutes_range p).map (get lev')
  rw [List.map_map,List.map_congr_left
    (f := get lev' ∘ act p) (g := get lev) (fun v hv => level v (List.mem_range.mp hv))] at perm
  exact ((levelOrder_perm N lev).map (get lev)).trans
    (perm.trans ((levelOrder_perm N lev').map (get lev')).symm)

theorem sorted_mono (lev : Array ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    get (sortedLevels N lev) i ≤ get (sortedLevels N lev) j := by
  rcases hij.eq_or_lt with rfl | lt
  · exact le_rfl
  have lj : j < ((levelOrder N lev).map (get lev)).length := by
    rwa [List.length_map, levelOrder_length]
  have li := lt.trans lj
  rw [sortedLevels,get_toArray,get_toArray,List.getD_eq_getElem _ _ li,
    List.getD_eq_getElem _ _ lj]
  exact (sorted_pairwise N lev).rel_getElem_of_lt li lj lt

/-- The two roots occupy exactly the first two positions, in either order. -/
theorem sorted_zero_iff (ha : a < N) (hb : b < N) (hab : a ≠ b)
    (zero : ∀ v < N, get lev v = 0 ↔ v ∈ [a,b]) :
    ∀ u < N, get (sortedLevels N lev) u = 0 ↔ u ∈ [0,1] := by
  let p := (levelSort N lev).denote N
  let i := act p⁻¹ a
  let j := act p⁻¹ b
  have hi : i < N := act_lt p⁻¹ ha
  have hj : j < N := act_lt p⁻¹ hb
  have ne : i ≠ j := (act_injective p⁻¹).ne hab
  have at_root (v : ℕ) (hv : v < N) :
      get (sortedLevels N lev) v = 0 ↔ i = v ∨ j = v := by
    rw [sorted_get lev hv,zero _ (act_lt p hv)]
    simp only [i,j,act_inv_eq_iff,List.mem_cons,List.not_mem_nil,or_false]
    simp [p,eq_comm]
  have upper := max_lt hi hj
  have last : get (sortedLevels N lev) (max i j) = 0 :=
    (at_root _ upper).mpr (by omega)
  have first (v : ℕ) (hv : v ≤ 1) : i = v ∨ j = v :=
    (at_root v (by omega)).mp (Nat.eq_zero_of_le_zero
      ((sorted_mono lev (by omega : v ≤ max i j) upper).trans last.le))
  have f := first 0 (by decide)
  have s := first 1 (by decide)
  intro v hv
  rw [at_root v hv]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Placement
