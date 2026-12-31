module

public import GraphCounting.Wilf.InsertionStripDP
public import GraphCounting.Wilf.FourierMachine
import Mathlib.Data.List.GetD

/-! # The strip table along a grid split

Each row now supplies scalar weights for the possible numbers of
assigned stars. The new entry for r stars sums over the j assigned
to this row and reads the previous entry for the remaining r−j.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.WeightedRows

open Fourier.Machine

def initial (m l : ℕ) : List (List ℕ) :=
  (List.range (l+1)).map fun r => baseCodec.nat m (if r = 0 then 1 else 0)

def entry (m : ℕ) (prior w : List (List ℕ)) (r : ℕ) :=
  baseCodec.total m (r+1) fun j =>
    baseCodec.mul m (baseCodec.nat m (r.choose j))
      (baseCodec.mul m (w.getD j []) (prior.getD (r-j) []))

def advance (m l : ℕ) (prior w : List (List ℕ)) :=
  (List.range (l+1)).map (entry m prior w)

def state (m l : ℕ) (W : List (List (List ℕ))) :=
  W.foldl (advance m l) (initial m l)

def count (m l : ℕ) (W : List (List (List ℕ))) : List ℕ :=
  (state m l W).getD l []

private theorem read_range (f : ℕ → List ℕ) {r l : ℕ} (hr : r ≤ l) :
    ((List.range (l+1)).map f).getD r [] = f r := by
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_map,List.getElem_range]

/-- The input weights are needed only through l. The same bound holds
for all lookups made while computing any entry of the next row. -/
theorem state_eq {a l : ℕ} (m : ℕ) {W : List (List (List ℕ))}
    (test : Fin a → ℕ → Scalar m) (len : W.length = a)
    (ok : ∀ (i : Fin a) (j : ℕ), j ≤ l →
      (W.getD i.val []).getD j [] = baseCodec.encode m (test i j))
    {r : ℕ} (hr : r ≤ l) :
    (state m l W).getD r [] = baseCodec.encode m (table a test r) := by
  induction W using List.reverseRecOn generalizing a r with
  | nil =>
    rw [List.length_nil] at len
    subst a
    rw [state,List.foldl_nil,initial,read_range _ hr,baseCodec.nat_eq,table]
    split <;> simp
  | append_singleton W w ih =>
    rw [List.length_append,List.length_singleton] at len
    subst a
    have old (i : Fin W.length) (j : ℕ) (hj : j ≤ l) :
        (W.getD i.val []).getD j [] = baseCodec.encode m (test i.castSucc j) := by
      have h := ok i.castSucc j hj
      rwa [Fin.val_castSucc,List.getD_append _ _ _ _ i.isLt] at h
    have last (j : ℕ) (hj : j ≤ l) :
        w.getD j [] = baseCodec.encode m (test (Fin.last W.length) j) := by
      have h := ok (Fin.last W.length) j hj
      simpa only [Fin.val_last,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
        List.getD_cons_zero] using h
    have step : state m l (W ++ [w]) = advance m l (state m l W) w := by
      simp [state,List.foldl_append]
    rw [step,advance,read_range _ hr,entry,table]
    apply baseCodec.total_eq
    intro j hj
    rw [last j ((Nat.le_of_lt_succ hj).trans hr),
      ih (fun i => test i.castSucc) rfl old ((Nat.sub_le r j).trans hr),
      baseCodec.nat_eq,baseCodec.mul_eq,baseCodec.mul_eq]

theorem count_eq {a l : ℕ} (m : ℕ) {W : List (List (List ℕ))}
    (test : Fin a → ℕ → Scalar m) (len : W.length = a)
    (ok : ∀ (i : Fin a) (j : ℕ), j ≤ l →
      (W.getD i.val []).getD j [] = baseCodec.encode m (test i j)) :
    count m l W = baseCodec.encode m (rowTable l a test (Fin.last l)) := by
  rw [rowTable_eq,Fin.val_last]
  exact state_eq m test len ok le_rfl

end GraphCounting.Wilf.Insertion.Strip.WeightedRows
