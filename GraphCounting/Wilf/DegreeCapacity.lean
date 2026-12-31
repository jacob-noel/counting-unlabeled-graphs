module

public import GraphCounting.Wilf.DegreeCopies
public import GraphCounting.Wilf.DegreeReserveSearch
public import GraphCounting.Wilf.DegreeTriangleTime
public import GraphCounting.Wilf.InsertionLowerTest

/-! # Applying the two length estimates to the same layout

The load used in the entropy estimate is the actual load assigned by
the cyclic rows. The bound on copies concerns the five trees with the
same order, radius, block length and grid as in Table 11.1.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees

open Insertion Insertion.Strip Insertion.Lower LocalDivision Cslib.BitString
open scoped Classical

variable {n k s T d m h : ℕ} {S : Finset ℕ}

namespace Layout.Params

variable (p : Params n s T (blockSize n k) k d)
    (sum : (∑ i, beta n s T k d i) = 2*m)

include p sum in
theorem middle_data : Middle n k s T m (load (used n s k d)) :=
  ⟨p.size, lt_of_lt_of_le (by decide : 0 < 2) p.large, p.mid, p.room, p.load_bound, sum⟩

include p sum in
theorem grid_fits (rows : s = Reserve.rows n (blockSize n k) k)
    (limit : h ≤ 2*(Fourier.degreeCap n + 2*n)) (large : cutoff ≤ k) :
    Table.overhead n h ≤ width T m ∧ Strip.fits n k (width T m - Table.overhead n h) := by
  have big : 130^2 ≤ k := le_trans (by decide : 130^2 ≤ cutoff) large
  have used := (Reserve.selected big p.mid).2.2
  rw [← rows] at used
  have hn : 0 < n := by have := p.size; omega
  exact of_decide_eq_true ((p.middle_data sum).test_large used
    (Table.overhead_bound hn limit) large)

end Layout.Params

/-- Read b independent bits as a rank. -/
def middleGraphs (hm : m ≤ T.choose 2) :
    Word (width T m) ↪ Reflection.FixedSize T m :=
  (equivFin (width T m)).toEmbedding.trans
    ((Fin.castLEEmb (width_limit hm).1).trans (Binomial.fromRank T m))

theorem middleGraphs_read (hm : m ≤ T.choose 2) (w : Word (width T m)) :
    Binomial.rankGraph T (Reflection.Machine.board (middleGraphs hm w).val) =
      binaryValue (List.ofFn w).reverse := by
  rw [binaryValue_reverse_ofFn]
  let v := Fin.castLEEmb (width_limit hm).1 (equivFin _ w)
  have h := Binomial.rank_make (n := T) (m := m) v.isLt
  rw [Binomial.makeGraph_eq] at h
  exact h

end GraphCounting.Wilf.Degrees
