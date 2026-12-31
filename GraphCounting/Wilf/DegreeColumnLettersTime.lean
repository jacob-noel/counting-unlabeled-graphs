module

public import GraphCounting.Wilf.DegreeColumnLetters
public import GraphCounting.Wilf.DegreeWeightStripsTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Polynomial bit time for retrieving column letters -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool}
    {n a key i : X → ℕ} {h : X → Header} {G : X → Board} {marks : X → List ℕ}

theorem keyBlock_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hk : ComputableInPolyTime key src encUnary) :
    ComputableInPolyTime (fun x => keyBlock (n x) (a x) (h x) (key x)) src encRowBlock := by
  apply listGetDWithInput _ (const 0)
  apply filterWithInput (rowBlocks_time hn ha hh)
  have p := fst src encRowBlock
  exact decide_eq' (stripKey_time (hn.comp p) (snd src encRowBlock))
    ((unary_div' hk hn).comp p)

theorem leadingCode_time (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime marks src (encList encUnary)) :
    ComputableInPolyTime (fun x => leadingCode (a x) (marks x)) src encUnary := by
  have i := listGetDWithInput hm (const 0) 0
  have j := listGetDWithInput hm (const 1) 0
  exact ite_decide (unary_le' (const 2) hm.length_list')
    (unary_add' (const 4) (unary_add' (unary_mul' i ha) j))
    (ite_decide (decide_eq' hm.length_list' (const 1)) (const 3) (const 2))

theorem trailingBit_time (hm : ComputableInPolyTime marks src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => trailingBit (marks x) (i x)) src encBool := by
  have j := listGetDWithInput hm (const 1) 0
  refine bool_and' (bool_and' (unary_le' (const 2) hm.length_list') (unary_lt' j hi)) ?_
  apply anyWithInput hm
  exact decide_eq' (snd src encUnary) (hi.comp (fst src encUnary))

theorem markedStream_time (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime marks src (encList encUnary)) :
    ComputableInPolyTime (fun x => markedStream (a x) (marks x)) src (encList encUnary) := by
  refine cons' (leadingCode_time ha hm) ?_
  apply mapWithInput (range.comp ha)
  have flag := trailingBit_time (hm.comp (fst src encUnary)) (snd src encUnary)
  exact flag.ite (const 1) (const 0)

theorem columnStream_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hG : ComputableInPolyTime G src encBoard) (hk : ComputableInPolyTime key src encUnary) :
    ComputableInPolyTime (fun x => columnStream (n x) (a x) (h x) (G x) (key x))
      src (encList encUnary) :=
  markedStream_time ha (columnMarks_time hG (keyBlock_time hn ha hh hk) (unary_mod' hk hn))

end GraphCounting.Wilf.Degrees.Reserve.Machine
