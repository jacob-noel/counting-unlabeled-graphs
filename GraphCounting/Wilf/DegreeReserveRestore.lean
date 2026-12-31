module

public import GraphCounting.Wilf.DegreeLayoutTime
public import GraphCounting.Wilf.DegreeReflectionCheck

/-! # Restoring the graph at a floor position

The degree word is checked against the size of the middle graph and
the number of edges. Reverse reflection then gives a candidate, whose
actual degrees must agree with the saved word.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Layout.Machine

def validDigits (T m : ℕ) (w : List ℕ) : Bool :=
  decide (w.length = T) && !(w.any fun i => decide (T ≤ i)) && decide (w.sum = 2*m)

def candidate (n s T k d : ℕ) (H : Board) (w : List ℕ) : Bool × Board :=
  checkedRestore T (profile n s T k d) w H

def checkDegrees (T : ℕ) (G : Board) (w : List ℕ) : Bool :=
  decide (digits T G = w)

section Correctness

variable {n s T a k d m : ℕ}

theorem validDigits_iff (T m : ℕ) (u : Reflection.Profile T) :
    validDigits T m (List.ofFn u) = true ↔ (∀ i, u i < T) ∧ ∑ i, u i = 2*m := by
  simp [validDigits,List.sum_ofFn,List.mem_ofFn]

theorem candidate_eq (p : Layout.Params n s T a k d)
    (size : ∑ i, Layout.beta n s T k d i = 2*m)
    (H : SimpleGraph (Fin T)) (u : Reflection.Profile T)
    (test : (∀ i, u i < T) ∧ ∑ i, u i = 2*m) :
    (candidate n s T k d (board H) (List.ofFn u)).2 =
      board (Reflection.recover (Layout.beta n s T k d) u H) := by
  have bound (i : Fin T) : Layout.beta n s T k d i ≤ T :=
    (Nat.sub_le _ _).trans p.room.le
  rw [candidate,checkedRestore_snd,profile_eq,restore_eq (test.2.trans size.symm) bound (fun i => (test.1 i).le)]

theorem checkDegrees_iff (G : SimpleGraph (Fin T)) (u : Reflection.Profile T) :
    checkDegrees T (board G) (List.ofFn u) = true ↔ Reflection.degrees G = u := by
  rw [checkDegrees,decide_eq_true_eq,digits_eq,List.ofFn_injective.eq_iff]

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {T m : X → ℕ}
    {G : X → Board} {w : X → List ℕ}

theorem validDigits_time (hT : ComputableInPolyTime T src encUnary)
    (hm : ComputableInPolyTime m src encUnary)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => validDigits (T x) (m x) (w x)) src encBool := by
  have len := decide_eq' hw.length_list' hT
  have total := decide_eq' (unary_sum.comp hw) (unary_mul' (const 2) hm)
  apply bool_and' (bool_and' len _) total
  apply bool_not.comp
  apply anyWithInput hw
  exact unary_le' (hT.comp (fst src encUnary)) (snd src encUnary)

theorem checkDegrees_time (hT : ComputableInPolyTime T src encUnary)
    (hG : ComputableInPolyTime G src encBoard)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => checkDegrees (T x) (G x) (w x)) src encBool :=
  decide_eq' (digits_time hT hG) hw

end GraphCounting.Wilf.Degrees.Reserve.Machine
