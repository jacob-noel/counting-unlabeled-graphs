module

public import GraphCounting.Wilf.DegreeLex
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Lexicographic intervals in a finite language

A prefix occupies an interval whose width is its number of completions.
The next digit partitions it into consecutive subintervals. We prove
the decoding invariant for every offset in a nonempty interval, so the
same unranking algorithm recovers partial words and complete words.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset

variable {ι : Type} [Fintype ι] (W : ι → List ℕ)

def languageCount (u : List ℕ) : ℕ :=
  #{i | (W i).take u.length = u}

theorem languageCount_pos {u : List ℕ} :
    0 < languageCount W u ↔ ∃ i, (W i).take u.length = u := by
  simp only [languageCount,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem languageCount_word (i : ι) : 0 < languageCount W (W i) :=
  (languageCount_pos W).mpr ⟨i,List.take_length⟩

section Offsets

variable (count : List ℕ → ℕ)

theorem skip_succ (u : List ℕ) (j : ℕ) :
    skip count u (j+1) = skip count u j + count (u ++ [j]) := by
  rw [skip,skip,List.range_succ,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton]

private theorem skip_mono (u : List ℕ) : Monotone (skip count u) :=
  monotone_nat_of_le_succ fun d => by rw [skip_succ]; exact Nat.le_add_right _ _

theorem rank_append (u : List ℕ) (j : ℕ) :
    rank count (u ++ [j]) = rank count u + skip count u j := by
  rw [rank,rank,List.length_append,List.length_singleton,List.range_succ,List.map_append,
    List.sum_append,List.map_singleton,List.sum_singleton,List.take_append_length,
    List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero]
  apply congrArg (· + skip count u j)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have lt := List.mem_range.mp ht
  rw [List.take_append_of_le_length lt.le,List.getD_append _ _ _ _ lt]

/-- Interior offsets force the digit, even when some other digits
have no completions and their left endpoints coincide. -/
private theorem select_digit {u : List ℕ} {a j r : ℕ} (lt : j < a)
    (inside : r < count (u ++ [j])) :
    advance count a (u,skip count u j + r) = (u ++ [j], r) := by
  have choice : Nat.findGreatest (fun d => skip count u d ≤ skip count u j + r) (a-1) = j := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => Nat.le_add_right _ _, ?_⟩
    intro d hd _
    have le := skip_mono count u (show j+1 ≤ d from hd)
    rw [skip_succ] at le
    exact ((Nat.add_lt_add_left inside _).trans_le le).not_ge
  simp only [advance,choice,Nat.add_sub_cancel_left]

end Offsets

/-- Completions under different next digits are disjoint. Their union
over any initial set of digits is contained in the parent interval. -/
theorem language_skip_le (u : List ℕ) (j : ℕ) :
    skip (languageCount W) u j ≤ languageCount W u := by
  classical
  let children (d : ℕ) := univ.filter fun i => (W i).take (u.length+1) = u ++ [d]
  have disjoint : ((List.range j).toFinset : Set ℕ).PairwiseDisjoint children := by
    intro d _ e _ ne
    apply disjoint_left.mpr
    intro i hd he
    have same := (mem_filter.mp hd).2.symm.trans (mem_filter.mp he).2
    exact ne (by simpa using List.append_cancel_left same)
  rw [skip,← List.sum_toFinset _ List.nodup_range]
  simp only [languageCount,List.length_append,List.length_singleton]
  rw [← card_biUnion disjoint]
  apply card_le_card
  intro i hi
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hi
  have eq := congrArg (List.take u.length) (mem_filter.mp hd).2
  rw [List.take_take,min_eq_left (Nat.le_succ _),List.take_append_length] at eq
  exact mem_filter.mpr ⟨mem_univ _,eq⟩

theorem language_interval (u : List ℕ) :
    rank (languageCount W) u + languageCount W u ≤ Fintype.card ι := by
  induction u using List.reverseRecOn with
  | nil => simp [rank,languageCount]
  | append_singleton u j ih =>
    rw [rank_append,Nat.add_assoc,← skip_succ]
    exact (Nat.add_le_add_left (language_skip_le W u (j+1)) _).trans ih

theorem language_prefix_rank_lt {u : List ℕ} (pos : 0 < languageCount W u) :
    rank (languageCount W) u < Fintype.card ι :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) (language_interval W u)

theorem language_rank_lt (i : ι) :
    rank (languageCount W) (W i) < Fintype.card ι :=
  language_prefix_rank_lt W (languageCount_word W i)

variable {a m : ℕ}

/-- After reading the prefix the decoder is at its given offset. -/
theorem language_advance {u : List ℕ} {r : ℕ} (small : ∀ d ∈ u, d < a)
    (inside : r < languageCount W u) :
    (advance (languageCount W) a)^[u.length] ([],rank (languageCount W) u + r) = (u,r) := by
  induction u using List.reverseRecOn generalizing r with
  | nil => simp [rank]
  | append_singleton u j ih =>
    have parent : skip (languageCount W) u j + r < languageCount W u := by
      have le := language_skip_le W u (j+1)
      rw [skip_succ] at le
      exact (Nat.add_lt_add_left inside _).trans_le le
    have first := ih (fun d hd => small d (List.mem_append_left _ hd)) parent
    rw [List.length_append,List.length_singleton,Function.iterate_succ_apply',
      rank_append,Nat.add_assoc,first]
    exact select_digit _ (small j (by simp)) inside

private theorem keep_initial (count : List ℕ → ℕ) (a : ℕ) (u : List ℕ) (r t : ℕ) :
    (((advance count a)^[t] (u,r)).1).take u.length = u := by
  have longer : ∃ v, ((advance count a)^[t] (u,r)).1 = u ++ v := by
    induction t with
    | zero => exact ⟨[],(List.append_nil _).symm⟩
    | succ t ih =>
      obtain ⟨v,eq⟩ := ih
      rw [Function.iterate_succ_apply']
      simp only [advance,eq,List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨v,eq⟩ := longer
  rw [eq,List.take_append_length]

variable (len : ∀ i, (W i).length = m) (digits : ∀ i, ∀ d ∈ W i, d < a)

include len digits

/-- Any address in a nonempty prefix interval decodes to an extension
of that prefix. The continuation is allowed to depend on the address. -/
theorem language_take_unrank {u : List ℕ} {r : ℕ} (inside : r < languageCount W u) :
    (unrank (languageCount W) a m (rank (languageCount W) u + r)).take u.length = u := by
  obtain ⟨i,eq⟩ := (languageCount_pos W).mp (Nat.zero_lt_of_lt inside)
  have bound : u.length ≤ m := by
    have size := congrArg List.length eq
    rw [List.length_take,len] at size
    exact size.symm.trans_le (min_le_right _ _)
  have small (d : ℕ) (h : d ∈ u) : d < a :=
    digits i d (List.mem_of_mem_take (eq.symm ▸ h))
  rw [unrank,← Nat.sub_add_cancel bound,Function.iterate_add_apply,language_advance W small inside]
  exact keep_initial _ _ _ _ _

theorem language_prefix_unrank {u : List ℕ} (pos : 0 < languageCount W u) :
    (unrank (languageCount W) a m (rank (languageCount W) u)).take u.length = u :=
  language_take_unrank W len digits pos

theorem language_unrank_rank (i : ι) :
    unrank (languageCount W) a m (rank (languageCount W) (W i)) = W i := by
  have run := language_advance W (digits i) (languageCount_word W i)
  rw [len,Nat.add_zero] at run
  exact congrArg Prod.fst run

/-- When distinct objects have distinct words, every rank below the
cardinality is used exactly once. This includes the empty language. -/
theorem language_rank_bijective (inj : Function.Injective W) :
    Function.Bijective (fun i => (⟨rank (languageCount W) (W i),language_rank_lt W i⟩ :
      Fin (Fintype.card ι))) := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  intro i j eq
  apply inj
  exact (language_unrank_rank W len digits i).symm.trans
    ((congrArg (unrank (languageCount W) a m) (congrArg Fin.val eq)).trans
      (language_unrank_rank W len digits j))

end GraphCounting.Wilf.Degrees.Reserve.Machine
