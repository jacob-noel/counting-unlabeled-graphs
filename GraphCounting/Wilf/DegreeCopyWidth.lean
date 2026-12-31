module

public import GraphCounting.Wilf.DegreeCapacity
public import GraphCounting.Wilf.DegreeLayoutTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The number of bits read from a reserved position

The number of chosen edges in the middle graph is half the sum of
its degree profile. This lets the machine compute the bit width
before reading a position or guessing any graph.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open Insertion Strip Lower Turing.MultiTapeTM ComputableInPolyTime

def copyWidth (n k d : ℕ) : ℕ :=
  let s := Reserve.rows n (blockSize n k) k
  let T := n-1-s
  let degrees := Layout.Machine.profile n s T k d
  width T (degrees.sum / 2)

theorem copyWidth_time {X : Type} {src : X ↪ List Bool} {n k d : X → ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => copyWidth (n x) (k x) (d x)) src encUnary := by
  have s := Reserve.rows_poly hn (Reserve.blockSize_poly hn hk) hk
  have T := unary_sub' (unary_sub' hn (const 1)) s
  have degrees := Layout.Machine.profile_time hn s T hk hd
  exact width_poly T (unary_div' (unary_sum.comp degrees) (const 2))

theorem copyWidth_eq {n k d m : ℕ}
    (size : let s := Reserve.rows n (blockSize n k) k
            ∑ i, Layout.beta n s (n-1-s) k d i = 2*m) :
    copyWidth n k d = width (n-1-Reserve.rows n (blockSize n k) k) m := by
  dsimp only at size
  simp only [copyWidth,Layout.Machine.profile_eq,List.sum_ofFn,size,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end GraphCounting.Wilf.Degrees
