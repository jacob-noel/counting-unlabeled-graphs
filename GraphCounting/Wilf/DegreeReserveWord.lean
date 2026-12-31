module

public import GraphCounting.Wilf.DegreePrepare
public import GraphCounting.Wilf.DegreeReserveBinary
public import GraphCounting.Wilf.DegreeReserveRead

/-! # The two directions of the word reservation

The prepared input determines the common degree, the last degree,
and the dimensions of the middle square. Its target degree sum fixes
the number of edges used for the binomial rank.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Insertion Insertion.Strip LocalDivision Cslib.BitString

def packWord (x : Prepared) (r : ℕ) : Board × ℕ :=
  let n := x.1.length
  let k := x.2.1
  let d := x.2.2
  let a := blockSize n k
  let s := rows n a k
  let T := n-1-s
  let m := (Layout.Machine.profile n s T k d).sum / 2
  pack x.1 n s T a k d (Binomial.makeGraph T m r)

def unpackWord (x : Prepared) (U : Board) (z : ℕ) : Bool × ℕ :=
  let n := x.1.length
  let k := x.2.1
  let d := x.2.2
  let a := blockSize n k
  let s := rows n a k
  let T := n-1-s
  let m := (Layout.Machine.profile n s T k d).sum / 2
  extract T m (reservedWidth x) (unpack x.1 n s T a k d m U z)

variable {bits : List Bool} {n k d m : ℕ}
  (p : let a := blockSize n k
       let s := rows n a k
       Layout.Params n s (n-1-s) a k d)
  (len : bits.length = n)
  (size : let s := rows n (blockSize n k) k
          ∑ i, Layout.beta n s (n-1-s) k d i = 2*m)

include len size

theorem packWord_eq (w : Word (Lower.width (n-1-rows n (blockSize n k) k) m)) :
    let a := blockSize n k
    let s := rows n a k
    let T := n-1-s
    packWord (bits,k,d) (equivFin (Lower.width T m) w).val =
      pack bits n s T a k d (board (middleGraphs (p.middle_data size).edge_limit w).val) := by
  dsimp only at size
  simp only [packWord,len,Layout.Machine.profile_eq,List.sum_ofFn,size,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),Binomial.makeGraph_eq]
  rfl

theorem unpackWord_eq (U : Board) (z : ℕ) :
    let a := blockSize n k
    let s := rows n a k
    let T := n-1-s
    unpackWord (bits,k,d) U z =
      extract T m (Lower.width T m) (unpack bits n s T a k d m U z) := by
  dsimp only at size
  simp only [unpackWord,len,reservedWidth,copyWidth_eq size,Layout.Machine.profile_eq,
    List.sum_ofFn,size,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end GraphCounting.Wilf.Degrees.Reserve.Machine
