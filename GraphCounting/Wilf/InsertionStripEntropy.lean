module

public import GraphCounting.Wilf.InsertionStripEstimate

/-! # The pattern count in Lemma 11.1

The height is selected by an integer cube comparison. The half-cost
budget M is allowed to be a half-integer. All logarithms in the entropy
are converted to bits by division by log 2.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Real
open scoped Classical

variable {n k : ℕ} {σ : Equiv.Perm (Fin n)}

/-- The greatest integer r with r³ ≤ (n−1)/k, with minimum height two. -/
def blockSize (n k : ℕ) :=
  max 2 (Nat.findGreatest (fun r => r^3 * k ≤ n-1) n)

theorem block_lower : 2 ≤ blockSize n k := le_max_left _ _

theorem block_cubic (hk : 0 < k) : n-1 < (blockSize n k + 1)^3 * k := by
  by_contra! h
  have le : blockSize n k + 1 ≤ n := by
    calc
      _ ≤ (blockSize n k + 1)^3 := Nat.le_self_pow (by decide) _
      _ ≤ (blockSize n k + 1)^3 * k := Nat.le_mul_of_pos_right _ hk
      _ ≤ n := h.trans (Nat.sub_le _ _)
  exact Nat.findGreatest_is_greatest (P := fun r => r^3 * k ≤ n-1)
    (Nat.lt_succ_of_le (le_max_right _ _)) le h

theorem block_large (ha : 3 ≤ blockSize n k) : (blockSize n k)^3 * k ≤ n-1 := by
  let r := Nat.findGreatest (fun r => r^3 * k ≤ n-1) n
  have e : blockSize n k = r := by change 3 ≤ max 2 r at ha; exact max_eq_right (by omega)
  rw [e]
  exact Nat.findGreatest_spec (P := fun i => i^3 * k ≤ n-1) (Nat.zero_le n) (by simp)

def odds (n k : ℕ) : ℝ := (k:ℝ) / (↑(n-1-k) : ℝ)

theorem block_window (hk : 0 < k) (mid : 2*k ≤ n-1) :
    Window (blockSize n k) (odds n k) := by
  have low : (0:ℝ) < k := by exact_mod_cast hk
  have le : (k:ℝ) ≤ (↑(n-1-k):ℝ) := by exact_mod_cast (show k ≤ n-1-k by omega)
  have high := low.trans_le le
  refine ⟨block_lower, div_pos low high, (div_le_one high).mpr le, ?_, ?_⟩
  · rw [odds, inv_div, div_le_iff₀ low]
    exact_mod_cast (Nat.sub_le (n-1) k).trans (block_cubic (n := n) hk).le
  · intro large
    rw [odds, div_mul_eq_mul_div, div_le_iff₀ high]
    have claim : k * blockSize n k ^ 3 ≤ 2 * (n-1-k) := by
      rw [mul_comm]
      exact (block_large large).trans (by omega)
    exact_mod_cast claim

def entropy (x y : ℝ) := (x*log ((x+y)/x) + y*log ((x+y)/y)) / log 2

def halfCost (n k : ℕ) : ℝ := (n:ℝ)*k / 2

def reference (n k : ℕ) : ℝ := entropy (halfCost n k) (n.choose 2 - halfCost n k)

theorem half_complement (mid : 2*k ≤ n-1) :
    (n.choose 2:ℝ) - halfCost n k = (n:ℝ)*(↑(n-1-k):ℝ)/2 := by
  have eq := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_choose_two n)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at eq
  rw [halfCost, Nat.cast_sub (show k ≤ n-1 by omega)]
  linarith

theorem odds_eq (hk : 0 < k) (mid : 2*k ≤ n-1) :
    odds n k = halfCost n k / (n.choose 2 - halfCost n k) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [half_complement mid, odds, halfCost]
  field_simp

private theorem entropy_power {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2:ℝ)^entropy x y = (1+x/y)^(x+y) / (x/y)^x := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have eq : 1+x/y = (x+y)/y := by field_simp; ring
  rw [eq]
  apply log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
    (by exact Set.mem_Ioi.mpr (by positivity))
  rw [log_rpow (by norm_num), entropy, div_mul_cancel₀ _ h2.ne',
    log_div (by positivity) hx.ne', log_div (by positivity) hy.ne',
    log_div (by positivity) (by positivity), log_rpow (by positivity),
    log_rpow (by positivity), log_div (by positivity) hy.ne', log_div hx.ne' hy.ne']
  ring

theorem reference_power (hk : 0 < k) (mid : 2*k ≤ n-1) :
    (2:ℝ)^reference n k =
      (1+odds n k)^(n.choose 2) / (odds n k)^(halfCost n k) := by
  have hn : 0 < n := by omega
  have comp : 0 < n-1-k := by omega
  have hx : 0 < halfCost n k := by unfold halfCost; positivity
  have hy : 0 < (n.choose 2:ℝ) - halfCost n k := by rw [half_complement mid]; positivity
  rw [odds_eq hk mid, reference, entropy_power hx hy, add_sub_cancel, rpow_natCast]

/-- Equation (11.6) uniformly over the permutation and side assignment. -/
theorem pattern_count (hk : 0 < k) (mid : 2*k ≤ n-1) (side : Cycles σ → Bool) :
    (#{P : Pattern side (blockSize n k) | patternCost P ≤ n*k} : ℝ) ≤
      (2:ℝ)^(12*n + theta * reference n k) := by
  have h := (block_window hk mid).retained side k
  rw [rpow_add (by norm_num), mul_comm theta, rpow_mul (by norm_num) (reference n k) theta, reference_power hk mid,
    show (12:ℝ)*n = ↑(12*n:ℕ) by push_cast; rfl, rpow_natCast]
  exact h

end GraphCounting.Wilf.Insertion.Strip
