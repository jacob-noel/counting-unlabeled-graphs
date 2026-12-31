module

public import GraphCounting.Wilf.InsertionStripCount
import Mathlib.Data.Nat.ModEq

/-! # Reading the low cost coefficients from a single integer

Evaluate the prefix product of §11.4 at a power of two larger than
the number of patterns. Reduction modulo the next place value cuts
off all higher costs. Modulo the base minus one, each retained pattern
then contributes one, independently of its cost.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset

def packedBase (n : ℕ) : ℕ := 2 ^ (n.choose 2 + 2)

def unpackCount (n k w : ℕ) : ℕ :=
  w % (packedBase n)^(n*k+1) % (packedBase n-1)

section Arithmetic

variable {α : Type} (s : Finset α) (cost : α → ℕ) {z d : ℕ}

private theorem fits (small : s.card < z) (bound : ∀ x ∈ s, cost x ≤ d) :
    ∑ x ∈ s, z ^ cost x < z ^ (d+1) := by
  have pos := Nat.zero_lt_of_lt small
  calc
    ∑ x ∈ s, z ^ cost x ≤ ∑ _ ∈ s, z ^ d :=
      sum_le_sum fun x hx => Nat.pow_le_pow_right pos (bound x hx)
    _ = s.card * z ^ d := by rw [sum_const,smul_eq_mul]
    _ < z * z ^ d := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos pos)
    _ = z ^ (d+1) := (pow_succ' z d).symm

private theorem collapse (pos : 0 < z) :
    (∑ x ∈ s, z ^ cost x) ≡ s.card [MOD z-1] := by
  classical
  have one : z ≡ 1 [MOD z-1] := ((Nat.modEq_iff_dvd' pos).mpr (dvd_refl _)).symm
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert x s hx ih =>
    rw [sum_insert hx,card_insert_of_notMem hx,Nat.add_comm s.card]
    exact Nat.ModEq.add (by simpa using one.pow (cost x)) ih

/-- Retain the low places, then sum them without wraparound. -/
theorem unpack_powers (small : s.card < z-1) (d : ℕ) :
    (∑ x ∈ s, z ^ cost x) % z ^ (d+1) % (z-1) = #{x ∈ s | cost x ≤ d} := by
  let keep := s.filter (fun x => cost x ≤ d)
  have few : keep.card < z-1 := (card_filter_le _ _).trans_lt small
  have low : (∑ x ∈ keep, z ^ cost x) < z ^ (d+1) :=
    fits keep cost (by omega) (fun _ h => (mem_filter.mp h).2)
  have high : z ^ (d+1) ∣ ∑ x ∈ s with ¬cost x ≤ d, z ^ cost x :=
    dvd_sum fun _ hx => pow_dvd_pow z (lt_of_not_ge (mem_filter.mp hx).2)
  rw [← sum_filter_add_sum_filter_not s (fun x => cost x ≤ d),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd high,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt low]
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt few] using collapse keep cost (show 0 < z by omega)

end Arithmetic

open scoped Classical
variable {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

theorem pattern_lt_base (j : Fin a) (side : Cycles σ → Bool) :
    Fintype.card (Pattern side a) < packedBase n - 1 := by
  have bound := pattern_bound j side
  have pos : 0 < 2 ^ n.choose 2 := Nat.pow_pos (by decide)
  rw [packedBase,pow_add]
  omega

theorem Prefix.packed_sum (p : Prefix side a) (j : Fin a) :
    (p.countProduct j (packedBase n : ℤ)).toNat =
      ∑ P : Pattern side a with p.accepts P, packedBase n ^ patternCost P := by
  rw [countProduct_eq,← Int.toNat_natCast (∑ P : Pattern side a with p.accepts P,
    packedBase n ^ patternCost P)]
  simp only [Nat.cast_sum,Nat.cast_pow]

/-- Even the untruncated evaluation occupies at most one block of
N+2 bits for each possible cost from zero through n(n-1). -/
theorem Prefix.packed_size (p : Prefix side a) (j : Fin a) :
    (p.countProduct j (packedBase n : ℤ)).toNat.size ≤ (n.choose 2+2)*(n*(n-1)+1) := by
  rw [Nat.size_le,pow_mul,packed_sum]
  apply fits _ _ _ (fun P _ => cost_bound j P)
  exact (card_le_univ _).trans_lt ((pattern_lt_base j side).trans_le (Nat.sub_le _ _))

theorem Prefix.count_packed (p : Prefix side a) (j : Fin a) (k : ℕ) :
    unpackCount n k (p.countProduct j (packedBase n : ℤ)).toNat = (p.retained k).card := by
  rw [unpackCount,packed_sum,retained,← filter_filter]
  exact unpack_powers _ _ ((card_le_univ _).trans_lt (pattern_lt_base j side)) _

end GraphCounting.Wilf.Insertion.Strip
