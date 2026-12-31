module

public import GraphCounting.Wilf.DegreeReserveRead
public import GraphCounting.Wilf.DegreeReflectionCheckTime
import GraphCounting.Wilf.DegreeScanCompareTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Bit cost of reading a floor position

Divide the binary position by the place value of the degree word.
The quotient supplies the assignment rank. The final test recomputes
both the pattern and position from the candidate.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Layout.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {bits : X → List Bool}
    {n s T a k d m r z : X → ℕ} {G H U : X → Board} {w : X → List ℕ}

theorem readMiddle_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hU : ComputableInPolyTime U src encBoard)
    (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => readMiddle (bits x) (n x) (s x) (T x) (a x) (d x) (U x) (r x))
      src encBoard := by
  have word := boardUnrank_time hb hn hs ha hd hU hr
  exact middle_time hs hT (paint_time hn hs ha hd hU word)

theorem restoreChecked_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hT : ComputableInPolyTime T src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hH : ComputableInPolyTime H src encBoard)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => restoreChecked (n x) (s x) (T x) (k x) (d x) (m x) (H x) (w x))
      src (encProd encBool (encProd encBool encBoard)) := by
  have out := checkedRestore_time hT (profile_time hn hs hT hk hd) hw hH
  have checked := (checkDegrees_time hT out.snd' hw).ite
    ((const (encOut := encBool) true).prod out.snd') (const (false,[]))
  exact (validDigits_time hT hm hw).ite (out.fst'.prod checked) (const (false,false,[]))

theorem readCandidate_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hU : ComputableInPolyTime U src encBoard)
    (hz : ComputableInPolyTime z src encNat) :
    ComputableInPolyTime (fun x =>
      readCandidate (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (m x) (U x) (z x))
      src (encProd encBool (encProd encBool encBoard)) := by
  have rank := binary_div' hz (binary_pow' (unary_to_binary.comp hn) hT)
  have room := boardCount_time hb hn hs ha hd hU
  have square := readMiddle_time hb hn hs hT ha hd hU rank
  exact ite_decide (binary_lt' rank room)
    (restoreChecked_time hn hs hT hk hd hm square (degreeWord_time hn hT hz))
    (const (false,false,[]))

theorem agrees_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hU : ComputableInPolyTime U src encBoard) (hz : ComputableInPolyTime z src encNat)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x =>
      agrees (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (U x) (z x) (G x))
      src encBool := by
  have fresh := pack_time hb hn hs hT ha hk hd hG
  exact bool_and' (samePattern_time hn ha hd fresh.fst' hU) (decide_eq' fresh.snd' hz)

theorem unpack_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hU : ComputableInPolyTime U src encBoard)
    (hz : ComputableInPolyTime z src encNat) :
    ComputableInPolyTime (fun x =>
      unpack (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (m x) (U x) (z x))
      src (encProd encBool encBoard) := by
  have result := readCandidate_time hb hn hs hT ha hk hd hm hU hz
  have valid := agrees_time hb hn hs hT ha hk hd hU hz result.snd'.snd'
  have pass := bool_and' (bool_and' result.fst' result.snd'.fst') valid
  exact pass.ite result.snd' (const (false,[]))

end GraphCounting.Wilf.Degrees.Reserve.Machine
