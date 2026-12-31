module

public import GraphCounting.Wilf.DegreeLex
public import GraphCounting.Wilf.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Bit cost of ranking and unranking by prefix counts

Digits and word lengths are unary. The residual rank and the counts
are binary. Even for an inconsistent counting function each step
appends one bounded digit and can only decrease the residual rank.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev encState := encProd (encList encUnary) encNat

private theorem state_bound (count : List ℕ → ℕ) (a m r i : ℕ) (hi : i ≤ m) :
    (encState ((advance count a)^[i] ([],r))).length ≤
      2 * (m * (2*a+1)) + 1 + (encNat r).length := by
  have inv (j : ℕ) :
      let s := (advance count a)^[j] ([],r)
      s.1.length = j ∧ (∀ d ∈ s.1, d ≤ a) ∧ s.2 ≤ r := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨len,small,le⟩ := ih
      simp only [advance,List.length_append,List.length_singleton,len,List.mem_append,
        List.mem_singleton]
      refine ⟨trivial,?_,(Nat.sub_le _ _).trans le⟩
      rintro d (hd | rfl)
      · exact small d hd
      · exact (Nat.findGreatest_le _).trans (Nat.sub_le _ _)
  obtain ⟨len,small,le⟩ := inv i
  rw [encState,length_encProd]
  refine Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 ?_)) (length_encNat_mono le)
  apply length_encList_le_mul encUnary (len.le.trans hi)
  intro d hd
  simpa only [encUnary_apply,List.length_replicate] using small d hd

variable {X : Type} {src : X ↪ List Bool} {count : X → List ℕ → ℕ}
  {w : X → List ℕ} {a m r : X → ℕ}

private theorem skip_time {Y : Type} {input : Y ↪ List Bool} {x : Y → X}
    {word : Y → List ℕ} {j : Y → ℕ}
    (hc : ComputableInPolyTime (fun p => count p.1 p.2) (encProd src (encList encUnary)) encNat)
    (hx : ComputableInPolyTime x input src)
    (hw : ComputableInPolyTime word input (encList encUnary))
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun y => skip (count (x y)) (word y) (j y)) input encNat := by
  apply binary_sum.comp
  apply mapWithInput (range.comp hj)
  have p := fst input encUnary
  have child := (snoc encUnary).comp ((hw.comp p).prod (snd input encUnary))
  exact hc.comp ((hx.comp p).prod child)

theorem rank_time
    (hc : ComputableInPolyTime (fun p => count p.1 p.2) (encProd src (encList encUnary)) encNat)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => rank (count x) (w x)) src encNat := by
  apply binary_sum.comp
  apply mapWithInput (range.comp hw.length_list')
  have p := fst src encUnary
  have word := hw.comp p
  have v := snd src encUnary
  exact skip_time hc p (listTakeWithInput word v) (listGetDWithInput word v 0)

private theorem advance_time
    (hc : ComputableInPolyTime (fun p => count p.1 p.2) (encProd src (encList encUnary)) encNat)
    (ha : ComputableInPolyTime a src encUnary) :
    ComputableInPolyTime (fun p => advance (count p.1) (a p.1) p.2)
      (encProd src encState) encState := by
  have x := fst src encState
  have state := snd src encState
  have p := fst (encProd src encState) encUnary
  have offset := skip_time hc p.fst' p.snd'.fst' (snd _ encUnary)
  have digit := findGreatest (predicate := fun s j => skip (count s.1) s.2.1 j ≤ s.2.2)
    (unary_sub' (ha.comp x) (const 1)) (binary_le' offset p.snd'.snd')
  exact ((snoc encUnary).comp (state.fst'.prod digit)).prod
    (binary_sub' state.snd' (skip_time hc x state.fst' digit))

theorem unrank_time
    (hc : ComputableInPolyTime (fun p => count p.1 p.2) (encProd src (encList encUnary)) encNat)
    (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime m src encUnary)
    (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => unrank (count x) (a x) (m x) (r x)) src
      (encList encUnary) := by
  have prefixSize := hm.polyBounded.mul (((PolyBounded.const 2).mul ha.polyBounded).add (.const 1))
  have total := (((PolyBounded.const 2).mul prefixSize).add (.const 1)).add hr.polyBounded_length
  have init := (const (encOut := encList encUnary) []).prod hr
  exact (iterateWith (step := fun x => advance (count x) (a x)) id' hm init
    (advance_time hc ha) total (fun x => state_bound (count x) (a x) (m x) (r x))).fst'

end GraphCounting.Wilf.Degrees.Reserve.Machine
