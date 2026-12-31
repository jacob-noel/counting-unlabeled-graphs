module

public import GraphCounting.Wilf.InsertionFactorialGap
public import GraphCounting.Wilf.InsertionRoundedEntropy
public import GraphCounting.Wilf.DegreeTriangle

/-! # Why individual graphs do not fit in the floor positions

For the identity with every vertex on the low side, a graph with
floor(nk/2) edges meets the cost bound. Already this one layer has
more graphs than all floor positions together, uniformly for large k.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Strip Filter Real
open scoped Topology Classical

/-- The loss from rounding and the binomial estimate is smaller than
the factorial saving in Proposition 12.2. -/
theorem layer_larger : ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (S : Finset ℕ),
    2*k ≤ n-1 → (∀ d ∈ S, min d (n-1-d) ≤ k) →
    Fintype.card (Floor n (blockSize n k) k S) < (n.choose 2).choose (n*k/2) := by
  obtain ⟨N,dominate⟩ := eventually_atTop.mp factorial_gap
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 4,
    error_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with k hk large small
  intro n S mid bound
  apply lt_of_le_of_lt (floors_le _ bound)
  have edges : n*k/2 ≤ n.choose 2 := by
    have := Nat.mul_le_mul_left n (show k ≤ n-1 by omega)
    rw [← Nat.two_mul_choose_two] at this
    omega
  have positive := Nat.choose_pos edges
  by_contra! tooMany
  have logs := Real.log_le_log (by exact_mod_cast positive : (0:ℝ) < (n.choose 2).choose (n*k/2))
    (by exact_mod_cast tooMany : ((n.choose 2).choose (n*k/2) : ℝ) ≤ Degrees.count n (· ∈ S))
  have compare := div_le_div_of_nonneg_right logs (by positivity : 0 ≤ log 2)
  have upper := log_upper large mid bound (positive.trans_le tooMany)
  have lower := rounded_lower (by omega : 0 < k) mid
  have gap := dominate n (by omega)
  change correction k / log 2 < 1 at small
  linarith only [gap,upper,lower,compare,small]

/-- Even the graphs at the largest admissible edge count of this
all-low layer cannot be given separate floor positions. -/
theorem no_individual_codes : ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (S : Finset ℕ),
    2*k ≤ n-1 → (∀ d ∈ S, min d (n-1-d) ≤ k) →
    IsEmpty (Degrees.Reflection.FixedSize n (n*k/2) ↪ Floor n (blockSize n k) k S) := by
  filter_upwards [layer_larger] with k compare
  intro n S mid bound
  refine ⟨fun code => ?_⟩
  have le := Fintype.card_le_of_embedding ((Degrees.Binomial.fromRank n (n*k/2)).trans code)
  rw [Fintype.card_fin] at le
  exact (compare n S mid bound).not_ge le

end GraphCounting.Wilf.Insertion.Upper
