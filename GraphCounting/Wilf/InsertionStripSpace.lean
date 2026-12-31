module

public import GraphCounting.Wilf.InsertionStripEntropy

/-! # The integer comparison in §12.3

Raising to the 48th power clears both the denominator of θ and the
half-integer in the reference entropy. The two sides of the resulting
comparison use only powers, products and natural-number subtraction.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Real Finset
open scoped Classical

variable {n k : ℕ} {σ : Equiv.Perm (Fin n)}

def numerator (n k : ℕ) := (n-1)^(2*n.choose 2) * (n-1-k)^(n*k)

def denominator (n k : ℕ) := (n-1-k)^(2*n.choose 2) * k^(n*k)

def fits (n k r : ℕ) :=
  2^(576*n) * (numerator n k)^23 ≤ 2^(48*r) * (denominator n k)^23

theorem squared_reference (hk : 0 < k) (mid : 2*k ≤ n-1) :
    ((2:ℝ)^reference n k)^2 = (numerator n k : ℝ) / (denominator n k : ℝ) := by
  have pos := (block_window hk mid).pos
  have sq : ((odds n k) ^ halfCost n k)^2 = odds n k ^ (n*k) := by
    rw [← rpow_mul_natCast pos.le,
      show halfCost n k * (↑(2:ℕ):ℝ) = ↑(n*k:ℕ) by unfold halfCost; push_cast; ring,
      rpow_natCast]
  have h : (0:ℝ) < (↑(n-1-k):ℝ) := by exact_mod_cast (show 0 < n-1-k by omega)
  have base : 1 + odds n k = (↑(n-1):ℝ) / (↑(n-1-k):ℝ) := by
    rw [odds, ← div_self h.ne', ← add_div, ← Nat.cast_add,
      Nat.sub_add_cancel (show k ≤ n-1 by omega)]
  rw [reference_power hk mid, div_pow, sq, base, ← pow_mul, mul_comm (n.choose 2) 2,
    odds, div_pow, div_pow, numerator, denominator]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem fits_iff (hk : 0 < k) (mid : 2*k ≤ n-1) (r : ℕ) :
    fits n k r ↔ (2:ℝ)^(12*n + theta*reference n k) ≤ (2:ℝ)^r := by
  have hd : 0 < denominator n k := by
    unfold denominator
    have : 0 < n-1-k := by omega
    positivity
  have h48 : ((2:ℝ)^(12*n + theta*reference n k))^48 =
      (2:ℝ)^(576*n) * (((2:ℝ)^reference n k)^2)^23 := by
    rw [← rpow_mul_natCast (by norm_num), ← pow_mul, ← rpow_mul_natCast (by norm_num),
      ← rpow_natCast (2:ℝ) (576*n), ← rpow_add (by norm_num)]
    congr 1
    unfold theta
    push_cast
    ring
  rw [← pow_le_pow_iff_left₀ (n := 48) (by positivity) (by positivity) (by decide),
    h48, squared_reference hk mid, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity),
    ← pow_mul, Nat.mul_comm r 48]
  unfold fits
  norm_cast

/-- Passing the integer test guarantees enough ranks on every side
assignment of every type. -/
theorem enough (hk : 0 < k) (mid : 2*k ≤ n-1) {r : ℕ} (ok : fits n k r)
    (side : Cycles σ → Bool) :
    #{P : Pattern side (blockSize n k) | patternCost P ≤ n*k} ≤ 2^r := by
  exact_mod_cast (pattern_count hk mid side).trans ((fits_iff hk mid r).mp ok)

end GraphCounting.Wilf.Insertion.Strip
