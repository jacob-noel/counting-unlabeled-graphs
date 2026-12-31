module

public import GraphCounting.Wilf.Membership.BurnsideData
public import GraphCounting.Counting
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
public import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Foundations.Data.BitString.Binary

/-! # Canonical short payloads for partitions

Row i holds the multiplicity of i+1 in little-endian binary.
The unary decoder saturates at n+1. A saturated entry makes the sum
too large, so the decoder remains injective on the valid domain.
-/

@[expose] public section

namespace GraphCounting.Wilf.Membership.PartitionWord

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

abbrev width (n : ℕ) := n * n.size

def copies (n : ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  boundedBinaryValue (n+1) (listRow n.size i w).reverse

def pieces (n : ℕ) (w : List Bool) : List ℕ :=
  (List.range n).flatMap fun i => List.replicate (copies n w i) (i+1)

def value (n : ℕ) (w : List Bool) : Multiset ℕ := pieces n w

def valid (n : ℕ) (w : List Bool) := (pieces n w).sum == n

variable {n : ℕ} {w : List Bool}

theorem positive (x : ℕ) (h : x ∈ value n w) : 0 < x := by
  change x ∈ pieces n w at h
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp h
  exact (List.mem_replicate.mp hx).2.symm ▸ Nat.succ_pos _

theorem valid_iff : valid n w = true ↔ value n w ∈ partitions n := by
  rw [valid, beq_iff_eq, mem_partitions]
  exact (and_iff_left positive).symm

theorem multiplicity (i : ℕ) :
    (value n w).count (i+1) = if i < n then copies n w i else 0 := by
  rw [value, Multiset.coe_count]
  unfold pieces
  generalize copies n w = f
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append, ih]
    by_cases h : i = n
    · subst i
      simp
    · simp [List.count_replicate, Ne.symm h, show i < n+1 ↔ i < n by omega]

/-- A multiplicity list with positive parts of total n fits in each field. -/
theorem count_le {s : Multiset ℕ} (hs : s ∈ partitions n) (x : ℕ) : s.count x ≤ n := by
  obtain ⟨eq,h⟩ := mem_partitions.mp hs
  exact (Multiset.count_le_card x s).trans (by
    have le := Multiset.card_nsmul_le_sum (show ∀ a ∈ s, 1 ≤ a from h)
    simpa [eq] using le)

def fields (n : ℕ) : (Fin (width n) → Bool) ≃ (Fin n → Fin (2 ^ n.size)) :=
  blocksEquiv.trans (Equiv.piCongrRight fun _ => equivFin n.size)

theorem copies_eq (b : Fin (width n) → Bool) (i : Fin n) :
    copies n (List.ofFn b) i.val = min (n+1) (fields n b i).val := by

  rw [copies, listRow_eq_ofFn _ i, ofList_ofFn, boundedBinaryValue_eq, binaryValue_reverse_ofFn]
  rfl

theorem read_field {b : Fin (width n) → Bool} (h : valid n (List.ofFn b) = true) (i : Fin n) :
    (fields n b i).val = (value n (List.ofFn b)).count (i.val+1) := by
  have small := count_le (valid_iff.mp h) (i.val+1)
  rw [multiplicity, ite_eq_left i.isLt, copies_eq] at small ⊢
  omega

def encode (s : Multiset ℕ) (hs : s ∈ partitions n) : Fin (width n) → Bool :=
  (fields n).symm fun i => ⟨s.count (i.val+1), (count_le hs _).trans_lt (Nat.lt_size_self n)⟩

theorem decode_encode (s : Multiset ℕ) (hs : s ∈ partitions n) :
    value n (List.ofFn (encode s hs)) = s := by
  ext x
  cases x with
  | zero =>
    rw [Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl _ (positive _ h))),
      Multiset.count_eq_zero_of_notMem (fun h => Nat.lt_irrefl _ ((mem_partitions.mp hs).2 _ h))]
  | succ i =>
    rw [multiplicity]
    split
    next hi =>
      let j : Fin n := ⟨i,hi⟩
      rw [copies_eq _ j, encode, Equiv.apply_symm_apply]
      exact min_eq_right ((count_le hs _).trans (Nat.le_succ _))
    next hi =>
      symm
      apply Multiset.count_eq_zero_of_notMem
      intro h
      have := (Multiset.le_sum_of_mem h).trans_eq (mem_partitions.mp hs).1
      omega

theorem encode_decode {b : Fin (width n) → Bool} (h : valid n (List.ofFn b) = true) :
    encode _ (valid_iff.mp h) = b := by
  apply (fields n).injective
  rw [encode, Equiv.apply_symm_apply]
  exact funext fun i => Fin.ext (read_field h i).symm

end GraphCounting.Wilf.Membership.PartitionWord
