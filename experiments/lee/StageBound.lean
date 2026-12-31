import StageMachine
import GraphIso.Valence.Step

/-! # Space for a layer's labeling coset

The word is a permutation of the attachment data. The solver returns
short generators even if the input presentation was long. Hence the
space needed for the next stage depends only on the graph order and
the degree bound.
-/

namespace Placement.Stage

open GraphIso GraphIso.Cost GraphIso.Graph GraphIso.TM

variable {s : Stage} {gs : GensData} {G B : GraphData} {roots : List ℕ} {L : ℕ}

/-- Each entry counts a subset of the vertices, plus an edge flag. -/
theorem data_valid (hg : LayeredD s.Δ s.N G roots s.lev) :
    (s.data G).Valid s.size (s.N + s.Δ + 2) := by
  refine ⟨data_size s G, fun i hi => ?_⟩
  unfold data
  by_cases old : i < s.N
  · rw [Valence.get_xArr_lt old]
    omega
  · let j := i - s.N
    have domain : i < s.N + Valence.nsub s.Δ s.points := hi
    have hj : j < Valence.nsub s.Δ s.points := by omega
    rw [show i = s.N + j by omega, Valence.get_xArr_sub hg.valid
      (Valence.pairwise_levList s.lev s.N s.r) hj]
    have count (T : Finset ℕ) : cnt G s.lev s.N s.r T ≤ s.N :=
      (List.length_filter_le _ _).trans List.length_range.le
    unfold xval
    have := count (Valence.subSet s.Δ (levList s.lev s.N s.r) j)
    split <;> omega

private theorem word_bound {q n : ℕ} {x : StrData} (valid : x.Valid n q) :
    (ser Ty.str x).length ≤ n * (q+1) + 1 := by
  have symbol (j : ℕ) : (ser .nat j).length ≤ j + 1 := by
    change (bits (toBits j) ++ [Sym.nd]).length ≤ _
    rw [List.length_append, length_bits, List.length_singleton]
    exact Nat.succ_le_succ (length_toBits_le j)
  have entry (v : ℕ) (hv : v ∈ x.toList) : (ser .nat v).length + 1 ≤ q + 1 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
    have h : i < x.size := by simpa using hi
    have value : x.toList[i] < q := by
      simpa [GraphIso.get,Array.getD,h] using valid.lt i (h.trans_eq valid.size)
    exact Nat.succ_le_succ ((symbol _).trans value)
  simp only [Ty.str,ser_array,List.length_append,length_serElems,List.length_singleton,
    List.map_reverse,List.sum_reverse]
  apply Nat.succ_le_succ
  apply le_trans (Solver.sum_map_le_sum_map x.toList _ (fun _ => q+1) entry)
  rw [GraphIso.sum_map_const,Array.length_toList,valid.size]

def outputCost (Δ L : ℕ) : ℕ :=
  let m := Valence.domBound Δ L
  m * (L + Δ + 2 + 1) + 1 + 8 * (m+1)^4

theorem outputCost_poly (Δ : ℕ) : Cslib.PolynomiallyBounded (outputCost Δ) := by
  unfold outputCost Valence.domBound
  dsimp only
  fun_prop

theorem result_bound (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) (hn : s.N ≤ L) :
    (s.result gs G).length ≤ outputCost s.Δ L := by
  have size : s.size ≤ Valence.domBound s.Δ L :=
    (Valence.domSize_le s.Δ s.lev s.N s.r).trans (by unfold Valence.domBound; gcongr)
  have out : s.result gs G = ser Machine.Output
      (labelData s.size (s.generators gs) s.window.1 (s.data G)) :=
    (congrArg (ser Machine.Output) (labelData_spec (input eq) (s.data G))).symm
  rw [out]
  change (ser Ty.str (s.selected gs G) ++
    ser (Ty.answer Ty.unit) (solve s.size (s.generators gs) (WinData.ofPoints s.size s.window.1)
      (s.selected gs G) (s.data G))).length ≤ _
  rw [List.length_append]
  apply (Nat.add_le_add
    (((select_realizes (input eq) _).serialized_length (data_size s G)).le.trans
      (word_bound (data_valid hg)))
    (coset_bound (input eq) _ _)).trans
  unfold outputCost
  dsimp only
  gcongr

end Placement.Stage

#print axioms Placement.Stage.result_bound
#print axioms Placement.Stage.outputCost_poly
