module

public import GraphCounting.Wilf.InsertionUpperWeights
public import GraphCounting.Wilf.InsertionUpperPermutations
public import GraphCounting.Wilf.DegreeJoins

/-! # Proposition 12.2. The upper bounds on available positions

These positions use the actual integer weights at the start of
Table 11.1. Averaging the representative bound over permutations gives
a rising factorial. Factoring out the first term at every position gives
the exponential upper bound.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Finset Real Strip
open scoped Classical

variable {n k : ℕ} {S : Finset ℕ}

/-- One copy for each integer position below the floor of W_P/L. -/
abbrev Floor (n a k : ℕ) (S : Finset ℕ) :=
  Σ j : Table.Start n a k, Fin (Table.weight a k S j / n.factorial)

theorem floors_le (a : ℕ) (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    Fintype.card (Floor n a k S) ≤ Degrees.count n (· ∈ S) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  rw [← Table.total a k S bound, Fintype.card_sigma, mul_sum]
  exact sum_le_sum fun i _ => by rw [Fintype.card_fin]; exact Nat.mul_div_le _ _

/-- The real-valued Burnside upper bound after inserting labels. -/
theorem count_le_product (hk : 0 < k) (mid : 2*k ≤ n-1)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    (Degrees.count n (· ∈ S) : ℝ) ≤
      (2:ℝ)^n / n.factorial * ∏ j ∈ range n, ((2:ℝ)^(reference n k/n) + j) := by
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_mul_eq_mul_div, le_div_iff₀ hf, mul_comm, ← Nat.cast_mul,
    Degrees.burnside, Nat.cast_sum, ← rising, mul_sum]
  exact sum_le_sum fun σ _ => fixed_bound σ hk mid bound

private theorem bound_factors (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∏ j ∈ range n, (x+j)) ≤ x^n * exp ((n.choose 2:ℝ)*x⁻¹) := by
  have le (j : ℕ) : x+j ≤ x * exp ((j:ℝ)*x⁻¹) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx.le)
    field_simp
    exact le_of_eq (by ring)
  refine (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => le j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_range, ← exp_sum, ← sum_mul, ← Nat.cast_sum,
    sum_range_id, Nat.choose_two_right]

theorem product_le_exp (hn : 0 < n) (b : ℝ) :
    ((2:ℝ)^n / n.factorial) * (∏ j ∈ range n, ((2:ℝ)^(b/n) + j)) ≤
      ((2:ℝ)^(b+n) / n.factorial) * exp ((n.choose 2:ℝ) * (2:ℝ)^(-(b/n))) := by
  have h := bound_factors n (show (0:ℝ) < 2^(b/n) by positivity)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div, mul_comm ((2:ℝ)^n), rpow_add (by norm_num), rpow_natCast,
    rpow_neg (by norm_num)]

/-- The three finite inequalities in Proposition 12.2. The bound is
uniform over every set in the specified two outer degree intervals. -/
theorem available (hk : 0 < k) (mid : 2*k ≤ n-1)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    Fintype.card (Floor n (blockSize n k) k S) ≤ Degrees.count n (· ∈ S) ∧
    (Degrees.count n (· ∈ S) : ℝ) ≤
      (2:ℝ)^n / n.factorial * ∏ j ∈ range n, ((2:ℝ)^(reference n k/n) + j) ∧
    (2:ℝ)^n / n.factorial * (∏ j ∈ range n, ((2:ℝ)^(reference n k/n) + j)) ≤
      (2:ℝ)^(reference n k+n) / n.factorial *
        exp ((n.choose 2:ℝ) * (2:ℝ)^(-(reference n k/n))) :=
  ⟨floors_le _ bound, count_le_product hk mid bound, product_le_exp (by omega) _⟩

end GraphCounting.Wilf.Insertion.Upper
