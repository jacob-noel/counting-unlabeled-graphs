module

public import GraphCounting.Wilf.DegreePatternRestore
public import GraphCounting.Wilf.DegreePatternCopies

/-! # Field bounds on the prepared network

The overhead pays for the stage, the type, the sides, both grid
tuples, the depth and the copy index. The remaining bits hold a
single pattern rank. Both trees that use this rank have the same
budget, fixed before any type or grid point is chosen.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open Insertion Insertion.Strip Reserve.Machine Fourier
open Turing.MultiTapeTM ComputableInPolyTime

def rankRoom (x : Prepared) : ℕ :=
  let n := x.1.length
  reservedWidth x - Table.overhead n (Fourier.Machine.H n)

theorem rankRoom_time : ComputableInPolyTime rankRoom encPrepared encUnary := by
  have n := length_bits.comp (fst encBits (encProd encUnary encUnary))
  have h := Fourier.Machine.grid_time.comp n
  have digits := binary_size.comp (unary_to_binary.comp h)
  have fields := unary_add' (unary_mul' (const 4) n) (const 5)
  exact unary_sub' reservedWidth_time (unary_add' (const 3) (unary_mul' digits fields))

noncomputable section

namespace Ready

open scoped Classical

variable {bits : List Bool} {k d : ℕ} (p : Ready bits k d)

attribute [local instance] prime

include p

theorem field_budget :
    Table.overhead bits.length (Fourier.Machine.H bits.length) + rankRoom (bits,k,d) =
        reservedWidth (bits,k,d) ∧
      fits bits.length k (rankRoom (bits,k,d)) := by
  have low : d ≤ (bits.length-1)/2 → d ≤ k := by
    have := p.bound d p.last
    omega
  have big := (by decide : 130^2 ≤ Lower.cutoff).trans p.large
  obtain ⟨params,_⟩ := Reserve.layout big p.mid (lt p.last) low p.parity
  obtain ⟨m,sz⟩ := params.even
  obtain ⟨le,ok⟩ := params.grid_fits sz rfl p.grid.2 p.large
  simp only [rankRoom,reservedWidth,copyWidth_eq sz]
  exact ⟨Nat.add_sub_of_le le,ok⟩

end Ready

/-- The ceiling of (11.6) is used only in the mathematical bound.
The short reader computes the exact rank width from prefix counts. -/
def rankLimit (n k : ℕ) : ℕ := ⌈12*(n:ℝ) + theta*reference n k⌉₊

theorem rankLimit_le_iff {n k r : ℕ} (hk : 0 < k) (mid : 2*k ≤ n-1) :
    rankLimit n k ≤ r ↔ fits n k r := by
  rw [fits_iff hk mid,rankLimit,Nat.ceil_le,← Real.rpow_natCast (2:ℝ) r,
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)]

namespace SignedInput

open scoped Classical
attribute [local instance] Ready.prime

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

include p

theorem enough_rank : fits bits.length k (rankLimit bits.length k) :=
  (rankLimit_le_iff p.nonzero p.mid).mp le_rfl

/-- A uniform bound on the index of a copy at any of the five stages. -/
theorem index_lt (c : p.network.Copy) : c.2.val < Fourier.Machine.H bits.length ^ 2 := by
  have limits := Table.node_bounds p.nonzero p.mid p.grid.1 (fun _ h => Ready.lt h) p.bound p.enough_rank
  exact c.2.isLt.trans_le (p.network.carry_le c.1 (limits.2 c.1))

theorem pattern_width (b : Table.Sides bits.length) :
    patternWidth bits.length (blockSize bits.length k) k (header b) ≤ rankLimit bits.length k :=
  patternWidth_le b p.nonzero p.mid p.enough_rank

/-- During the grid split the matrix specifies one complete pattern. -/
theorem split_rank (j : Table.Start bits.length (blockSize bits.length k) k) :
    (writePattern bits.length (blockSize bits.length k) k (header j.1)
      (Reflection.Machine.board (startGraph (positive _ _) j))).size ≤ rankLimit bits.length k := by
  obtain ⟨b,P⟩ := j
  have ha := positive bits.length k
  have budget := p.pattern_width b
  rw [patternWidth_eq b ha] at budget
  rw [writePattern_eq b ha k P]
  exact (Nat.size_le_size (Nat.le_sub_one_of_lt (patternRank b ha k P).isLt)).trans budget

/-- The join uses the first retained completion at every positive depth. -/
theorem join_fields (b : Table.Sides bits.length) (x : Table.GridAt (Fourier.Machine.H bits.length) b)
    {u : List (Letter (blockSize bits.length k))}
    (valid : (Table.patternTree bits.length (positive _ _) k (Fourier.Machine.H bits.length)).valid
      ⟨b,x⟩ u) :
    let code := treeCode bits.length (blockSize bits.length k) k (header b) (u.map letterCode)
    code.1 < Fourier.Machine.H bits.length ∧ code.2.size ≤ rankLimit bits.length k := by
  have ha := positive bits.length k
  have budget := p.pattern_width b
  rw [patternWidth_eq b ha] at budget
  refine ⟨?_,(treeCode_width b ha k x valid).trans budget⟩
  change (u.map letterCode).length < _
  rw [List.length_map]
  exact valid.1.trans_lt ((Nat.le_add_right _ _).trans_lt p.grid.1)

end SignedInput

end

end GraphCounting.Wilf.Degrees
