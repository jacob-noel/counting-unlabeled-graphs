module

public import GraphCounting.Wilf.DegreeCyclePerm
public import GraphCounting.Wilf.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Evaluating the consecutive cycles

For each candidate block compute the prefix sum and the length.
Only the block containing the vertex contributes a successor.
-/

@[expose] public section

namespace GraphCounting.Wilf.Consecutive

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {L : X → List ℕ} {n v : X → ℕ}

theorem nextLabel_time (hL : ComputableInPolyTime L src (encList encUnary))
    (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => nextLabel (L x) (v x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hL.length_list')
  have p := fst src encUnary
  have i := snd src encUnary
  have lengths := hL.comp p
  have vertex := hv.comp p
  have start := unary_sum.comp (listTakeWithInput lengths i)
  have len := listGetDWithInput lengths i 0
  have inside := decide_and (unary_le' start vertex) (unary_lt' vertex (unary_add' start len))
  have step := unary_add' (unary_sub' vertex start) (const 1)
  exact ite_decide inside (unary_add' start (unary_mod' step len)) (const 0)

theorem images_time (hL : ComputableInPolyTime L src (encList encUnary))
    (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (nextLabel (L x))) src
      (encList encUnary) := by
  apply mapWithInput (range.comp hn)
  exact nextLabel_time (hL.comp (fst src encUnary)) (snd src encUnary)

theorem images_eq (L : List ℕ) {n : ℕ} (size : L.sum = n) :
    (List.range n).map (nextLabel L) = List.ofFn (fun v : Fin n => (perm L size v).val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,perm_val]

end GraphCounting.Wilf.Consecutive
