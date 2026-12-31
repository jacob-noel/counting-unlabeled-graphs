module

public import GraphCounting.Wilf.DegreeReflectionCheck
public import GraphCounting.Wilf.DegreeReflectionUniform

/-! # Bit cost of checking the inverse visits

The reverse pass carries a flag recording whether every required
crossing was found. The flag adds three bits to the encoded board,
including the framing of the pair.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n k : X → ℕ} {b d : X → List ℕ}
    {m : X → Move} {B : X → Board} {s : X → Bool × Board}

theorem hit_time (hn : ComputableInPolyTime n src encUnary)
    (hm : ComputableInPolyTime m src encMove) (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => hit (n x) (m x) (B x)) src encBool := by
  have u := hm.fst'
  have v := hm.snd'.fst'
  have distance := intBin_natCast.comp (unary_to_binary.comp hm.snd'.snd')
  have found := crossing_time hn hB u v (intBin_neg.comp distance)
  exact ite_decide (decide_and (unary_lt' u hn) (unary_lt' v hn))
    (unary_le' found hn) (const true)

theorem checkedStep_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hs : ComputableInPolyTime s src (encProd encBool encBoard))
    (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => checkedStep (n x) (b x) (d x) (s x) (k x))
      src (encProd encBool encBoard) := by
  have chosen := choose_time hn hb (ticks_time hn hb hd hk)
  exact (bool_and' hs.fst' (hit_time hn chosen hs.snd')).prod
    (perform_time true hn chosen hs.snd')

private theorem checkedStep_bound (n : ℕ) (b d : List ℕ) (s : Bool × Board) (k : ℕ) :
    (encProd encBool encBoard (checkedStep n b d s k)).length ≤ 3 + width n := by
  have flag (v : Bool) : (encBool v).length = 1 := by cases v <;> rfl
  rw [length_encProd,flag]
  exact Nat.add_le_add_left (perform_bound _ _ _ _) 3


theorem checkedRestore_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => checkedRestore (n x) (b x) (d x) (B x)) src
      (encProd encBool encBoard) := by
  have order := (listReverse encUnary).comp (range.comp (unary_sub' hn (const 1)))
  have init := (const (encOut := encBool) true).prod hB
  have limit := init.polyBounded_length.add ((PolyBounded.const 3).add (width_bound hn))
  have p := fst (encProd src (encProd encBool encBoard)) encUnary
  have step := checkedStep_time (hn.comp p.fst') (hb.comp p.fst') (hd.comp p.fst')
    p.snd' (snd _ encUnary)
  apply foldlWith (step := fun x => checkedStep (n x) (b x) (d x)) id' order init step limit
  intro x i _
  have bounded (l : List ℕ) (q : Bool × Board) (cap : ℕ)
      (hq : (encProd encBool encBoard q).length ≤ cap)
      (hc : 3 + width (n x) ≤ cap) :
      (encProd encBool encBoard (l.foldl (checkedStep (n x) (b x) (d x)) q)).length ≤ cap := by
    induction l generalizing q with
    | nil => exact hq
    | cons j l ih => exact ih _ ((checkedStep_bound _ _ _ _ _).trans hc)
  exact bounded _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem visits_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => visits (n x) (b x) (d x) (B x)) src encBool :=
  (checkedRestore_time hn hb hd hB).fst'

end GraphCounting.Wilf.Degrees.Reflection.Machine
