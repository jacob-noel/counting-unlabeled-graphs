module

public import GraphCounting.Wilf.LayerBounds

/-! # Reading intersections by integer division

All supports are sets of distinct active primes. A common support of
size `j` contributes at least `P^j` to the gcd. For `1 ≤ j ≤ 4`, the
excess of each such contribution and the whole contribution of every
smaller intersection are bounded by one error term. Even across `n^6`
comparisons the sum of errors stays strictly below `P^j`.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

namespace Incidence

variable {n j : ℕ}

/-- One quotient for any list of comparisons, including lists with
repeated support pairs. -/
theorem intersection_digit {α : Type*} (T : Finset α) (A B : α → Finset ℕ)
    (hn : 0 < n) (hj : 1 ≤ j) (hj' : j ≤ 4) (ht : T.card ≤ n^6)
    (shape : ∀ i ∈ T, A i ⊆ (active n).toFinset ∧ B i ⊆ (active n).toFinset ∧
      (A i ∩ B i).card ≤ j) :
    (∑ i ∈ T, Nat.gcd (∏ p ∈ A i, p) (∏ p ∈ B i, p)) / P n ^ j =
      (T.filter fun i => (A i ∩ B i).card = j).card := by
  apply Rounding.digit T (fun i => (A i ∩ B i).card) _ hn hj hj' ht
  intro i hi
  obtain ⟨ha,hb,hc⟩ := shape i hi
  rw [gcd_product ha hb]
  exact ⟨hc, Forcing.product_bounds (Subset.trans inter_subset_left ha)⟩

end Incidence
end GraphCounting.Wilf.PrimeSearch
