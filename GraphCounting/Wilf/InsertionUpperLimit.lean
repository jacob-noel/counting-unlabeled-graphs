module

public import GraphCounting.Wilf.InsertionUpper

/-! # Uniform decay of the last term in Proposition 12.2

Keeping only the first entropy term suffices for the upper bound.
With u = (n−1)/k the remaining factor is bounded by k² u^(2−k/2).
For k at least four this is largest at u = 2, uniformly in n.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Finset Real Strip Filter
open scoped Topology Classical

variable {n k : ℕ} {S : Finset ℕ}

theorem reference_lower (hk : 0 < k) (mid : 2*k ≤ n-1) :
    (k:ℝ)/2 * log ((↑(n-1):ℝ)/k) ≤ reference n k / n * log 2 := by
  have hn : 0 < n := by omega
  have comp : 0 < n-1-k := by omega
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hx : 0 < halfCost n k := by unfold halfCost; positivity
  have hy : 0 < (n.choose 2:ℝ) - halfCost n k := by rw [half_complement mid]; positivity
  have ratio : (n.choose 2:ℝ) / halfCost n k = (↑(n-1):ℝ)/k := by
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.two_mul_choose_two n)
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul] at e
    unfold halfCost
    field_simp
    linarith
  have nonneg : 0 ≤ log ((n.choose 2:ℝ) / ((n.choose 2:ℝ) - halfCost n k)) :=
    log_nonneg ((one_le_div hy).mpr (by linarith))
  rw [reference, entropy, add_sub_cancel, ratio, div_mul_eq_mul_div _ _ (log 2),
    div_mul_cancel₀ _ h2.ne', le_div_iff₀ (by positivity)]
  have h := mul_nonneg hy.le nonneg
  unfold halfCost at *
  linarith

private theorem inv_power (hk : 0 < k) (mid : 2*k ≤ n-1) :
    (2:ℝ)^(-(reference n k/n)) ≤ ((↑(n-1):ℝ)/k)^(-(k:ℝ)/2) := by
  have pos : 0 < n-1 := by omega
  rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by positivity), exp_le_exp]
  linarith [reference_lower hk mid]

def correction (k : ℕ) := 4 * ((k:ℝ)^2 / (√2)^k)

theorem correction_zero : Tendsto correction atTop (𝓝 0) := by
  have h : (1:ℝ) < √2 := by
    simpa using sqrt_lt_sqrt zero_le_one (by norm_num : (1:ℝ) < 2)
  unfold correction
  simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 h).const_mul 4

theorem correction_bound (large : 4 ≤ k) (mid : 2*k ≤ n-1) :
    (n.choose 2:ℝ) * (2:ℝ)^(-(reference n k/n)) ≤ correction k := by
  have hk : 0 < k := by omega
  have near : (n.choose 2:ℝ) ≤ (↑(n-1):ℝ)^2 := by
    have le : n ≤ 2*(n-1) := by omega
    have nat : n.choose 2 ≤ (n-1)^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
      rw [Nat.two_mul_choose_two, sq, ← mul_assoc]
      exact Nat.mul_le_mul_right _ le
    exact_mod_cast nat
  let u := (↑(n-1):ℝ)/k
  have ge : 2 ≤ u := (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr (by exact_mod_cast mid)
  have hp : 0 < u := by linarith
  have neg : 2 + -(k:ℝ)/2 ≤ 0 := by
    have : (4:ℝ) ≤ k := by exact_mod_cast large
    linarith
  calc
    _ ≤ (↑(n-1):ℝ)^2 * u^(-(k:ℝ)/2) :=
      mul_le_mul near (inv_power hk mid) (by positivity) (by positivity)
    _ = (k:ℝ)^2 * u^(2 + -(k:ℝ)/2) := by
      rw [rpow_add hp, rpow_two, ← mul_assoc, ← mul_pow,
        show (k:ℝ) * u = ↑(n-1) by unfold u; field_simp]
    _ ≤ (k:ℝ)^2 * (2:ℝ)^(2 + -(k:ℝ)/2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by norm_num) ge neg) (by positivity)
    _ = correction k := by
      rw [correction, rpow_add (by norm_num), rpow_two, neg_div, rpow_neg (by norm_num),
        sqrt_eq_rpow, ← rpow_mul_natCast (by norm_num), show 1/2*(k:ℝ) = k/2 by ring]
      ring

theorem log_upper (large : 4 ≤ k) (mid : 2*k ≤ n-1)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) (pos : 0 < Degrees.count n (· ∈ S)) :
    log (Degrees.count n (· ∈ S)) / log 2 ≤
      reference n k - log n.factorial / log 2 + n + correction k / log 2 := by
  have hf := Nat.factorial_pos n
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h := (count_le_product (by omega) mid bound).trans (product_le_exp (by omega) _)
  have eq := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_rpow (by norm_num), log_exp] at eq
  rw [div_le_iff₀ h2]
  field_simp
  linarith [correction_bound large mid]

theorem error_zero : Tendsto (fun k => correction k / log 2) atTop (𝓝 0) := by
  simpa using correction_zero.div_const (log 2)

/-- The parameter chosen by §11.1. For nonempty S the supremum is a maximum. -/
def radius (n : ℕ) (S : Finset ℕ) := S.sup (fun d => min d (n-1-d))

theorem radius_bound (n : ℕ) (S : Finset ℕ) :
    ∀ d ∈ S, min d (n-1-d) ≤ radius n S :=
  fun _ h => Finset.le_sup (f := fun d => min d (n-1-d)) h

theorem radius_mid (n : ℕ) (S : Finset ℕ) : 2 * radius n S ≤ n-1 := by
  have h : radius n S ≤ (n-1)/2 := Finset.sup_le fun d _ => by omega
  omega

/-- The finite result with the degree parameter computed directly from
the allowed set. -/
theorem proposition_12_2 (n : ℕ) (S : Finset ℕ) (hk : 0 < radius n S) :
    let k := radius n S
    Fintype.card (Floor n (blockSize n k) k S) ≤ Degrees.count n (· ∈ S) ∧
    (Degrees.count n (· ∈ S) : ℝ) ≤
      (2:ℝ)^n / n.factorial * ∏ j ∈ range n, ((2:ℝ)^(reference n k/n) + j) ∧
    (2:ℝ)^n / n.factorial * (∏ j ∈ range n, ((2:ℝ)^(reference n k/n) + j)) ≤
      (2:ℝ)^(reference n k+n) / n.factorial *
        exp ((n.choose 2:ℝ) * (2:ℝ)^(-(reference n k/n))) :=
  available (n := n) (k := radius n S) (S := S) hk (radius_mid n S) (radius_bound n S)

/-- The entrance for the floor-position injection. Its cardinality bound
ensures that both logarithms have positive arguments. -/
theorem log_positions (large : 4 ≤ k) (mid : 2*k ≤ n-1)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) {b : ℕ}
    (reserve : 2^b ≤ Fintype.card (Floor n (blockSize n k) k S)) :
    let J := Fintype.card (Floor n (blockSize n k) k S)
    let R := Degrees.count n (· ∈ S)
    (b:ℝ) ≤ log J / log 2 ∧ log J / log 2 ≤ log R / log 2 ∧
      log R / log 2 ≤ reference n k - log n.factorial / log 2 + n + correction k / log 2 := by
  have floors := floors_le (blockSize n k) bound
  have pos := lt_of_lt_of_le (by positivity) reserve
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_,?_,log_upper large mid bound (pos.trans_le floors)⟩
  · rw [le_div_iff₀ h2, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast reserve)
  · exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (by exact_mod_cast floors)) h2.le

end GraphCounting.Wilf.Insertion.Upper
