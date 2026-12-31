module

public import GraphCounting.Wilf.DegreeCopyLabel
public import GraphCounting.Wilf.DegreeSmallFields

/-! # Width of every signed description

The two small lists accommodate a row tuple of length n+1 and a
prefix of length at most n. For the pattern join a single digit of
the second list records the depth, even at the empty root.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision.Unrestricted
open scoped Classical

def Fits (n q r : ℕ) (t : Label) : Prop :=
  t.1 < 5 ∧ t.2.1.length = headerWidth n ∧ t.2.2.1.size ≤ r ∧ SmallFits n q t.2.2.2

private theorem digits {q : ℕ} [NeZero q] (u : List (ZMod q)) :
    ∀ j ∈ u.map ZMod.val, j < q := by
  intro j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  exact ZMod.val_lt a

private theorem grid_bounds {n q : ℕ} [NeZero q] {b : Table.Sides n} (x : Table.GridAt q b) :
    (gridIndices x).length ≤ n+1 ∧ ∀ j ∈ gridIndices x, j < q := by
  refine ⟨by simp [gridIndices,Table.cycleWord],?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
  exact ZMod.val_lt _

private theorem tuple_bounds {n q : ℕ} [NeZero q] (y : Tuple n (ZMod q)) :
    (rowTuple y).length ≤ n+1 ∧ ∀ j ∈ rowTuple y, j < q :=
  ⟨by simp [rowTuple],digits _⟩

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)


include p in
theorem width : 2*bits.length < Fourier.Machine.H bits.length :=
  (Nat.le_add_left _ _).trans_lt p.grid.1

variable (i : ℕ) (hi : i < (Fourier.Machine.H bits.length)^2)
include hi

theorem grid_fits (v : (GridSplit.tree p).stage.Node) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k) (gridLabel i (GridSplit.key p v)) := by
  have valid := (GridSplit.tree p).valid v
  unfold GridSplit.key
  generalize (GridSplit.tree p).label v = t at valid ⊢
  obtain ⟨⟨b,P⟩,u⟩ := t
  have rank := p.split_rank ⟨b,P⟩
  rw [writePattern_eq] at rank
  have le : u.length ≤ bits.length-1 := valid.1
  dsimp only [Fits,gridLabel,GridSplit.address,SmallFits]
  exact ⟨by decide,headBits_length _,rank,hi,by simp,by simp,
    by simp only [List.length_map]; omega,
    fun j hj => (digits u j hj).trans_le (Nat.le_self_pow (by decide) _)⟩

include p in
theorem pattern_fits (v : (PatternJoin.preparedTree bits k).stage.Node) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k) (patternLabel i (PatternJoin.key v)) := by
  have valid := (PatternJoin.preparedTree bits k).valid v
  let t := (PatternJoin.preparedTree bits k).label v
  obtain ⟨depth,rank⟩ := p.join_fields t.1.1 t.1.2 valid
  have gs := grid_bounds t.1.2
  refine ⟨(by decide : 1 < 5),headBits_length _,rank,hi,gs.1,gs.2,?_,?_⟩
  · exact GridSplit.order p
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact depth.trans_le (Nat.le_self_pow (by decide) _)

theorem row_fits (v : (RowSplit.tree p).stage.Node) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k) (rowLabel i (RowSplit.key p v)) := by
  let t := (RowSplit.tree p).label v
  have gs := grid_bounds t.1.2
  dsimp only [Fits,rowLabel,RowSplit.key,RowSplit.address,SmallFits]
  exact ⟨by decide,headBits_length _,Nat.zero_le _,hi,gs.1,gs.2,
    by rw [List.length_map]; exact ((RowSplit.tree p).valid v).1,
    fun j hj => (digits t.2 j hj).trans_le (Nat.le_self_pow (by decide) _)⟩

theorem cycle_fits (v : (CycleJoin.tree p).stage.Node) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k)
      (cycleLabel i (CycleJoin.key p v)) := by
  let t := (CycleJoin.tree p).label v
  have gs := tuple_bounds t.1.2
  dsimp only [Fits,cycleLabel,CycleJoin.key,SmallFits]
  refine ⟨by decide,headBits_length _,Nat.zero_le _,hi,gs.1,gs.2,?_,?_⟩
  · rw [List.length_map]
    exact ((CycleJoin.tree p).valid v).1.trans (Nat.sub_le _ _)
  · intro j hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
    have big : 2 ≤ Fourier.Machine.H bits.length := p.order.trans PatternJoin.largeGrid.le
    rw [sq]
    exact (pairDigit_lt _ a).trans_le (Nat.mul_le_mul_right _ big)

theorem type_fits (v : (TypeJoin.tree p).stage.Node) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k)
      (typeLabel bits.length i (TypeJoin.key p v)) := by
  let t := (TypeJoin.tree p).label v
  have gs := tuple_bounds t.1
  dsimp only [Fits,typeLabel,TypeJoin.key,SmallFits]
  refine ⟨by decide,nullHead_length _,Nat.zero_le _,hi,gs.1,gs.2,?_,?_⟩
  · rw [List.length_map]
    exact ((TypeJoin.tree p).valid v).1.trans (Nat.sub_le _ _)
  · intro j hj
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
    exact a.isLt.trans_le (PatternJoin.largeGrid.trans_le (Nat.le_self_pow (by decide) _))

omit hi in
theorem label_fits (c : p.network.Copy) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankLimit bits.length k) (label p c) := by
  have index := p.index_lt c
  rcases c with ⟨v,i⟩
  rcases v with v|v|v|v|v
  · exact grid_fits p i.val index v
  · exact pattern_fits p i.val index v
  · exact row_fits p i.val index v
  · exact cycle_fits p i.val index v
  · exact type_fits p i.val index v

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
