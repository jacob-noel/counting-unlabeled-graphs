module

public import GraphCounting.Wilf.DegreeReflectionUniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose

/-! # Lexicographic ranks of edge sets of a given size

Read the positions in decreasing order. A zero at position i skips no
subsets, and a one skips all choices of the remaining k positions below i.
The state is just the number of ones still needed and the residual rank.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Binomial

open Finset

def step (t : ℕ) (s : ℕ × ℕ) :=
  if t.choose s.1 ≤ s.2 then (s.1-1, s.2 - t.choose s.1) else s

def state (N m r i : ℕ) :=
  (List.range N).reverse.foldl (fun s t => if i < t then step t s else s) (m,r)

def bit (N m r i : ℕ) :=
  let s := state N m r i
  decide (i.choose s.1 ≤ s.2)

def count (N : ℕ) (f : ℕ → Bool) := #{i ∈ range N | f i}

def rank (N : ℕ) (f : ℕ → Bool) :=
  ∑ i ∈ range N, if f i then i.choose (count (i+1) f) else 0

theorem state_last (N m r i : ℕ) (h : N ≤ i) : state N m r i = (m,r) := by
  induction N generalizing m r with
  | zero => rfl
  | succ N ih =>
    simp only [state,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons, ite_eq_right (show ¬ i < N by omega)]
    exact ih _ _ (by omega)

theorem bit_last (N m r : ℕ) : bit (N+1) m r N = decide (N.choose m ≤ r) := by
  simp only [bit,state,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.foldl_cons, ite_eq_right (lt_irrefl N)]
  change bit N m r N = _
  rw [bit,state_last _ _ _ _ le_rfl]

theorem bit_earlier {N i : ℕ} (h : i < N) (m r : ℕ) :
    bit (N+1) m r i = bit N (step N (m,r)).1 (step N (m,r)).2 i := by
  simp [bit,state,List.range_succ,h]

theorem count_congr {N : ℕ} {f g : ℕ → Bool} (h : ∀ i < N, f i = g i) :
    count N f = count N g := by
  exact congrArg Finset.card (filter_congr fun i hi => by rw [h i (mem_range.mp hi)])

theorem rank_congr {N : ℕ} {f g : ℕ → Bool} (h : ∀ i < N, f i = g i) :
    rank N f = rank N g := by
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [h i lt, count_congr (N := i+1) (g := g) (fun j hj => h j (by omega))]

theorem count_succ (N : ℕ) (f : ℕ → Bool) :
    count (N+1) f = count N f + if f N then 1 else 0 := by
  simp only [count,range_add_one,filter_insert]
  split <;> simp

theorem round_trip {N m r : ℕ} (h : r < N.choose m) :
    count N (bit N m r) = m ∧ rank N (bit N m r) = r := by
  induction N generalizing m r with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt fun hm =>
      Nat.not_lt_zero r (h.trans_eq (Nat.choose_eq_zero_of_lt hm)))
    subst m
    simp at h
    simp [count,rank,h]
  | succ N ih =>
    let s := step N (m,r)
    have limit : s.2 < N.choose s.1 := by
      cases m with
      | zero => simp [s,step,show r = 0 by simpa using h]
      | succ m =>
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one] at h
        by_cases e : N.choose (m+1) ≤ r
        · simp [s,step,e]; omega
        · simp [s,step,e]; omega
    obtain ⟨c,w⟩ := ih limit
    have same (i) (hi : i < N) : bit (N+1) m r i = bit N s.1 s.2 i := bit_earlier hi _ _
    have ce : count (N+1) (bit (N+1) m r) = m := by
      rw [count_succ,count_congr same,c,bit_last]
      cases m with
      | zero => simp [s,step,show r = 0 by simpa using h]
      | succ m => by_cases e : N.choose (m+1) ≤ r <;> simp [s,step,e]
    refine ⟨ce,?_⟩
    unfold rank
    rw [sum_range_succ, ce, bit_last]
    have prev : rank N (bit (N+1) m r) = s.2 := (rank_congr same).trans w
    unfold rank at prev
    rw [prev]
    by_cases e : N.choose m ≤ r
    · simp [s,step,e,Nat.sub_add_cancel]
    · simp [s,step,e]

end GraphCounting.Wilf.Degrees.Binomial
