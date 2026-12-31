module

public import GraphCounting.Wilf.DegreeLexWords
public import GraphCounting.Wilf.DegreeLex

/-! # Correctness of the strip word algorithms

At each position the starting offsets are the partial sums of the strip
widths. Ranking adds the offsets of the chosen rows. Unranking subtracts
them, maintaining the residual rank contributed by the remaining slots.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip
open scoped Classical

attribute [local instance] slotOrder

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}
    {count : List ℕ → ℕ}

private theorem slots_nodup : (slots P I).Nodup := by
  exact sort_nodup _ _

private theorem slots_all : (slots P I).toFinset = univ := by
  ext
  simp [slots]

variable (hc : Counts S P I count) (l : Later S P I)

include hc

private theorem skip_eq (v : Slot P I) (j : ℕ) (hj : j ≤ a) :
    skip count ((letters l).take ((slots P I).idxOf v)) j = Reserve.skip S (word l) v j := by
  rw [skip, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Reserve.skip]
  symm
  refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro t ht
    have lt := mem_range.mp ht
    exact ⟨⟨t,lt.trans_le hj⟩, mem_filter.mpr ⟨mem_univ _,lt⟩, rfl⟩
  · exact fun i _ => (hc l v i).symm

theorem Counts.rank_eq :
    rank count (letters l) = (Reserve.rank S P I l).val := by
  rw [rank, Reserve.rank_eq, prefixRank_sum, ← slots_all (P := P) (I := I),
    List.sum_toFinset _ slots_nodup]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [letters]
  intro j hj hj'
  have lt : j < (slots P I).length := by simpa using hj'
  have eq := skip_eq hc l (slots P I)[j] (word l (slots P I)[j]).val (Fin.isLt _).le
  rw [slots_nodup.idxOf_getElem] at eq
  rw [List.getElem_map, List.getElem_range, List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa [letters] using lt)]
  simp only [letters, List.getElem_map, contribution] at eq ⊢
  exact eq

private theorem advance_eq (ha : 0 < a) (v : Slot P I) (U : Finset (Slot P I))
    (gt : ∀ u ∈ U, v < u) :
    let w := (letters l).take ((slots P I).idxOf v)
    let r := ∑ u ∈ U, contribution l u
    advance count a (w,contribution l v + r) = (w ++ [(word l v).val], r) := by
  intro w r
  have off : skip count w (word l v).val = contribution l v :=
    skip_eq hc l v _ (word l v).isLt.le
  have digit : Nat.findGreatest (fun j => skip count w j ≤ contribution l v + r)
      (a-1) = (word l v).val := by
    have step := Nat.findGreatest_eq_iff.mp (Reserve.step_eq l v U gt (word l) (fun _ _ => rfl))
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨step.1,fun _ => off.trans_le (Nat.le_add_right _ _),?_⟩
    intro j lt le
    change ¬ skip count ((letters l).take ((slots P I).idxOf v)) j ≤ _
    rw [skip_eq hc l v j (by omega)]
    exact step.2.2 lt le
  simp only [advance,digit,off,Nat.add_sub_cancel_left]

private theorem run (ha : 0 < a) (L : List (Slot P I)) (sorted : L.Pairwise (· < ·))
    (pre : List (Slot P I)) (full : slots P I = pre ++ L) :
    (advance count a)^[L.length]
      (pre.map (fun v => (word l v).val), ∑ u ∈ L.toFinset, contribution l u) =
      (letters l,0) := by
  induction L generalizing pre with
  | nil => simp [letters,full]
  | cons v L ih =>
    obtain ⟨gt,sort⟩ := List.pairwise_cons.mp sorted
    have ne : v ∉ L.toFinset := fun h => (gt v (List.mem_toFinset.mp h)).ne rfl
    have unique : (pre ++ v :: L).Nodup := full ▸ slots_nodup
    have fresh : v ∉ pre := fun hv =>
      (List.nodup_append.mp unique).2.2 v hv v (List.mem_cons_self) rfl
    have pre_eq : (letters l).take ((slots P I).idxOf v) =
        pre.map (fun u => (word l u).val) := by
      rw [letters,full,List.idxOf_append_of_notMem fresh,List.idxOf_cons_self,
        Nat.add_zero, ← List.map_take,List.take_left]
    have step := advance_eq hc l ha v L.toFinset
      (fun w hw => gt w (List.mem_toFinset.mp hw))
    dsimp only at step
    rw [pre_eq] at step
    rw [List.length_cons, Function.iterate_succ_apply, List.toFinset_cons, sum_insert ne,step]
    simpa only [List.map_append,List.map_singleton] using
      ih sort (pre ++ [v]) (by simp [full])

theorem Counts.unrank_eq (ha : 0 < a) :
    unrank count a (slots P I).length (Reserve.rank S P I l).val = letters l := by
  have eq := run hc l ha (slots P I) (sortedLT_sort _).pairwise [] rfl
  rw [List.map_nil,slots_all] at eq
  rw [unrank,Reserve.rank_eq,prefixRank_sum,eq]

end GraphCounting.Wilf.Degrees.Reserve.Machine
