module

public import GraphCounting.Wilf.DegreeNormalize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Reading the radius of a degree mask

List the allowed degrees and take the maximum distance to the nearer
endpoint. Starting the maximum at zero also handles the empty mask.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open Insertion.Upper Turing.MultiTapeTM ComputableInPolyTime

def allowedList (bits : List Bool) : List ℕ :=
  (List.range bits.length).filter fun d => bits.getD d false

theorem mem_allowedList {bits : List Bool} {d : ℕ} :
    d ∈ allowedList bits ↔ d ∈ allowedSet bits := by
  simp only [allowedList,List.mem_filter,List.mem_range,allowedSet,Finset.mem_filter,
    Finset.mem_range]
  exact and_congr_right fun lt => by simp [lt]

theorem allowedList_time : ComputableInPolyTime allowedList encBits (encList encUnary) := by
  apply filterWithInput (range.comp bitsToList.length_list')
  exact listGetDWithInput (bitsToList.comp (fst encBits encUnary)) (snd encBits encUnary) false

private theorem radius_eq (bits : List Bool) :
    radius bits.length (allowedSet bits) =
      ((allowedList bits).map fun d => min d (bits.length-1-d)).foldl max 0 := by
  apply eq_of_forall_ge_iff
  intro k
  rw [radius,Finset.sup_le_iff]
  change _ ↔ (0 :: ((allowedList bits).map fun d => min d (bits.length-1-d))).max (by simp) ≤ k
  simp [List.max_le_iff,mem_allowedList]

theorem radius_time :
    ComputableInPolyTime (fun bits : List Bool => radius bits.length (allowedSet bits))
      encBits encUnary := by
  simp_rw [radius_eq]
  apply (unary_foldl_max 0).comp
  apply mapWithInput allowedList_time
  have n := bitsToList.length_list'.comp (fst encBits encUnary)
  have d := snd encBits encUnary
  exact unary_min' d (unary_sub' (unary_sub' n (const 1)) d)

end GraphCounting.Wilf.Degrees
