module

public import GraphCounting.Wilf.InsertionLowerBinomial

/-! # The uniform growth estimate (11.4)

We measure the height of a strip by h = ⌊log₂ a⌋, a positive integer.
The two terms of the entropy give n k h / 2 ≤ B ≤ 4 n k h. The threshold
for B to dominate any fixed multiple of n·size(n) depends only on that
multiple, even if n grows arbitrarily fast compared to k.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Lower

open Real Finset Strip

variable {n k : ℕ}

def height (n k : ℕ) := (blockSize n k).size - 1

theorem height_pos (n k : ℕ) : 0 < height n k := by
  have : 2 ≤ (blockSize n k).size := Nat.lt_size.mpr block_lower
  unfold height
  omega

theorem height_le (hn : 2 ≤ n) (k : ℕ) : height n k ≤ n.size :=
  (Nat.sub_le _ _).trans (Nat.size_le_size (max_le hn (Nat.findGreatest_le _)))

private theorem small_power (mid : 2*k ≤ n-1) : 2^height n k * k ≤ n-1 := by
  have ha : 2 ≤ blockSize n k := block_lower
  have h : 2^height n k ≤ blockSize n k := (rank_width (show 0 < blockSize n k by omega)).1
  refine (Nat.mul_le_mul_right k h).trans ?_
  rcases ha.eq_or_lt with e | e
  · rwa [← e]
  · exact (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)).trans (block_large e)

private theorem large_power (hk : 0 < k) : n ≤ 2^(6*height n k) * k := by
  have h := block_cubic (n := n) hk
  refine (show n ≤ (blockSize n k + 1)^3 * k by omega).trans (Nat.mul_le_mul_right k ?_)
  have ha : 2 ≤ (blockSize n k).size := Nat.lt_size.mpr block_lower
  refine (Nat.pow_le_pow_left (show blockSize n k + 1 ≤ 2^(blockSize n k).size from
    Nat.lt_size_self _) 3).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold height; omega)

/-- The first entropy term uses the odds (n−1)/k. -/
private theorem log_ratio (hk : 0 < k) (mid : 2*k ≤ n-1) :
    height n k * log 2 ≤ log ((↑(n-1):ℝ)/k) ∧
      log ((↑(n-1):ℝ)/k) ≤ 6 * height n k * log 2 := by
  have hn : 0 < n-1 := by omega
  have pk : (0:ℝ) < k := by positivity
  constructor
  · rw [← log_pow]
    apply log_le_log (by positivity)
    rw [le_div_iff₀ pk]
    exact_mod_cast small_power mid
  · rw [show (6:ℝ)*height n k = ↑(6*height n k:ℕ) by push_cast; rfl, ← log_pow]
    apply log_le_log (by positivity)
    rw [div_le_iff₀ pk]
    exact_mod_cast (Nat.sub_le n 1).trans (large_power (n := n) hk)

/-- The second summand y log(1+x/y) is between 0 and x. -/
private theorem remainder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ y * log ((x+y)/y) ∧ y * log ((x+y)/y) ≤ x := by
  refine ⟨mul_nonneg hy.le (log_nonneg ((one_le_div hy).mpr (by linarith))), ?_⟩
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < (x+y)/y)) hy.le).trans
  rw [mul_sub, mul_div_cancel₀ _ hy.ne', mul_one, add_sub_cancel_right]

theorem reference_bounds (hk : 0 < k) (mid : 2*k ≤ n-1) :
    (n:ℝ)*k*height n k / 2 ≤ reference n k ∧
      reference n k ≤ 4*n*k*height n k := by
  have hn : 0 < n := by omega
  have h2 : (0:ℝ) < log 2 := by positivity
  have hx : 0 < halfCost n k := by unfold halfCost; positivity
  have hy : 0 < (n.choose 2:ℝ) - halfCost n k := by
    have : 0 < n-1-k := by omega
    rw [half_complement mid]
    positivity
  have ratio : (n.choose 2:ℝ) / halfCost n k = (↑(n-1):ℝ)/k := by
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_choose_two n)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at e
    unfold halfCost
    field_simp
    linarith
  have height_ge : (1:ℝ) ≤ height n k := by exact_mod_cast height_pos n k
  have small : (1:ℝ) ≤ 2*height n k*log 2 := by nlinarith [Real.log_two_gt_d9]
  obtain ⟨low,high⟩ := log_ratio hk mid
  obtain ⟨pos,rem⟩ := remainder hx hy
  rw [add_sub_cancel] at pos rem
  rw [reference, entropy, add_sub_cancel, ratio, le_div_iff₀ h2, div_le_iff₀ h2]
  rw [show (n:ℝ)*k*height n k / 2 * log 2 = halfCost n k * (height n k * log 2) by
    unfold halfCost; ring, show (4:ℝ)*n*k*height n k*log 2 =
      halfCost n k * (6*height n k*log 2) + halfCost n k * (2*height n k*log 2) by
    unfold halfCost; ring]
  exact ⟨le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left low hx.le) pos,
    add_le_add (mul_le_mul_of_nonneg_left high hx.le) (rem.trans (le_mul_of_one_le_right hx.le small))⟩

/-- An explicit threshold for the elementary sublinear growth of bit length.
Splitting log k at 4C and using log x ≤ x suffices. -/
private theorem small_bits {C : ℕ} (hc : 0 < C) (hk : (6*C)^2 ≤ k) :
    C*(k.size + 6) ≤ k := by
  have pk : 0 < k := lt_of_lt_of_le (by positivity) hk
  have pc : (0:ℝ) < C := by positivity
  have x : (0:ℝ) < k := by positivity
  have h := size_lower k pk
  rw [Nat.cast_sub (Nat.size_pos.mpr pk), Nat.cast_one, le_div_iff₀ (by positivity)] at h
  have size : (1:ℝ) ≤ k.size := by exact_mod_cast Nat.size_pos.mpr pk
  have hs : (k.size:ℝ) - 1 ≤ 2*log k := by nlinarith [Real.log_two_gt_d9]
  have a := log_le_self (x := (k:ℝ)/(4*C)) (by positivity)
  rw [log_div x.ne' (by positivity), le_div_iff₀ (by positivity : (0:ℝ) < 4*C)] at a
  have b := log_le_self (x := (4:ℝ)*C) (by positivity)
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hk' : ((6:ℝ)*C)^2 ≤ k := by exact_mod_cast hk
  suffices (C:ℝ)*(k.size + 6) ≤ k by exact_mod_cast this
  nlinarith only [a, hk', mul_le_mul_of_nonneg_left hs pc.le,
    mul_le_mul_of_nonneg_left b pc.le, mul_le_mul_of_nonneg_left hc' pc.le, pc]

theorem uniform_bits {C : ℕ} (hc : 0 < C) (hk : (6*C)^2 ≤ k) (n : ℕ) :
    C*n.size ≤ k * height n k := by
  have pk : 0 < k := lt_of_lt_of_le (by positivity) hk
  have h : n.size ≤ 6*height n k + k.size := by
    rw [Nat.size_le, pow_add]
    exact (large_power (n := n) pk).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity))
  calc
    _ ≤ C*((k.size + 6)*height n k) := by
      apply Nat.mul_le_mul_left
      rw [add_mul]
      have := Nat.le_mul_of_pos_right k.size (height_pos n k)
      omega
    _ ≤ k * height n k := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (small_bits hc hk)

/-- The implied threshold in n log n = o(B) is uniform over orders n and
allowed degree sets of the same radius k. -/
theorem uniform_growth {C : ℕ} (hc : 0 < C) (hk : (12*C)^2 ≤ k) (mid : 2*k ≤ n-1) :
    (C:ℝ)*n*n.size ≤ reference n k := by
  have pk : 0 < k := lt_of_lt_of_le (by positivity) hk
  have e := uniform_bits (C := 2*C) (by omega) (by rwa [← mul_assoc] : (6*(2*C))^2 ≤ k) n
  have er : (2:ℝ)*C*n.size ≤ k * (height n k:ℝ) := by exact_mod_cast e
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left er (Nat.cast_nonneg (α := ℝ) n)])
    (reference_bounds pk mid).1

end GraphCounting.Wilf.Insertion.Lower
