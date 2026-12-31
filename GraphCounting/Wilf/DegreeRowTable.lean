module

public import GraphCounting.Wilf.InsertionStripDP
import Mathlib.Data.List.GetD

/-! # Evaluating the integer strip table of §11.2

The input contains one list of pass bits per row, indexed by the
number of assigned columns. Each update reads one row of counts and
constructs its successor. Missing bits are interpreted as false.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip.DP

open scoped Classical

def initial (l : ℕ) : List ℕ :=
  (List.range (l+1)).map fun r => if r = 0 then 1 else 0

def entry (prior : List ℕ) (w : List Bool) (r : ℕ) : ℕ :=
  ((List.range (r+1)).map fun j =>
    r.choose j * ((if w.getD j false then 1 else 0) * prior.getD (r-j) 0)).sum

def advance (l : ℕ) (prior : List ℕ) (w : List Bool) :=
  (List.range (l+1)).map (entry prior w)

def state (l : ℕ) (W : List (List Bool)) := W.foldl (advance l) (initial l)

def count (l : ℕ) (W : List (List Bool)) : ℕ := (state l W).getD l 0

theorem state_length (l : ℕ) (W : List (List Bool)) : (state l W).length = l+1 := by
  induction W using List.reverseRecOn with
  | nil => simp [state,initial]
  | append_singleton W w _ => simp [state,List.foldl_append,advance]

private theorem read_range (f : ℕ → ℕ) {r l : ℕ} (hr : r ≤ l) :
    ((List.range (l+1)).map f).getD r 0 = f r := by
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range]

/-- Every entry agrees with the abstract table, including the initial
row and the column for zero assignments. -/
theorem state_eq {a l : ℕ} {W : List (List Bool)} (test : Fin a → ℕ → Prop)
    (len : W.length = a)
    (ok : ∀ (i : Fin a) (j : ℕ), j ≤ l → ((W.getD i.val []).getD j false = true ↔ test i j))
    {r : ℕ} (hr : r ≤ l) :
    (state l W).getD r 0 = table a (fun i j => if test i j then 1 else 0) r := by
  induction W using List.reverseRecOn generalizing a r with
  | nil =>
    rw [List.length_nil] at len
    subst a
    exact read_range _ hr
  | append_singleton W w ih =>
    rw [List.length_append,List.length_singleton] at len
    subst a
    have old (i : Fin W.length) (j : ℕ) (hj : j ≤ l) :
        (W.getD i.val []).getD j false = true ↔ test i.castSucc j := by
      have h := ok i.castSucc j hj
      rwa [Fin.val_castSucc,List.getD_append _ _ _ _ i.isLt] at h
    have last (j : ℕ) (hj : j ≤ l) : w.getD j false = true ↔ test (Fin.last W.length) j := by
      have h := ok (Fin.last W.length) j hj
      simpa only [Fin.val_last,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
        List.getD_cons_zero] using h
    have step : state l (W ++ [w]) = advance l (state l W) w := by
      simp [state,List.foldl_append]
    rw [step,advance,read_range _ hr,entry,← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range,table]
    refine Finset.sum_congr rfl fun j hj => ?_
    have bound := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hr
    simp only [last j bound,ih (fun i => test i.castSucc) rfl old ((Nat.sub_le r j).trans hr),
      Nat.cast_id]

theorem count_eq {a l : ℕ} {W : List (List Bool)} (test : Fin a → ℕ → Prop)
    (len : W.length = a)
    (ok : ∀ (i : Fin a) (j : ℕ), j ≤ l → ((W.getD i.val []).getD j false = true ↔ test i j)) :
    count l W = rowTable l a (fun i j => if test i j then 1 else 0) (Fin.last l) := by
  rw [rowTable_eq,Fin.val_last]
  exact state_eq test len ok le_rfl

end GraphCounting.Wilf.Insertion.Strip.DP
