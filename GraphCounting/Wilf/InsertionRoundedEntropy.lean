module

public import GraphCounting.Wilf.InsertionUpperLimit
public import GraphCounting.Wilf.InsertionLowerBinomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Rounding the half-cost in §12.4

At fixed total N the derivative of the entropy in bits is log₂((N−x)/x).
Between 1 and N/2 it lies between zero and log₂ N. Rounding down therefore
costs at most log₂ N bits, before the binomial estimate of §11.4.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Real Strip

theorem entropy_fixed_deriv {N x : ℝ} (hx : 0 < x) (hy : x < N) :
    HasDerivAt (fun t => entropy t (N-t)) (log ((N-x)/x) / log 2) x := by
  have hN := hx.trans hy
  have h := sub_pos.mpr hy
  have d := hasDerivAt_id' x
  have e := d.const_sub N
  have total := hasDerivAt_const x N
  have left := (total.div d hx.ne').log (show N/x ≠ 0 by positivity)
  have right := (total.div e h.ne').log (show N/(N-x) ≠ 0 by positivity)
  convert ((d.mul left).add (e.mul right)).div_const (log 2) using 1
  · funext t
    simp only [entropy,add_sub_cancel]
    rfl
  dsimp
  rw [log_div h.ne' hx.ne',log_div hN.ne' hx.ne',log_div hN.ne' h.ne']
  field_simp
  ring

/-- Entropy changes by at most log₂ N on each interval of length at most
one in the lower half of the range, starting at or above one. -/
theorem entropy_round {N a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (step : b-a ≤ 1)
    (mid : 2*b ≤ N) :
    0 ≤ entropy b (N-b) - entropy a (N-a) ∧
      entropy b (N-b) - entropy a (N-a) ≤ log N / log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have upper : 0 ≤ log N / log 2 := div_nonneg (log_nonneg (by linarith)) h2.le
  rcases hab.eq_or_lt with rfl | lt
  · rw [sub_self]
    exact ⟨le_rfl,upper⟩
  have deriv (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x => entropy x (N-x)) (log ((N-t)/t) / log 2) t :=
    entropy_fixed_deriv (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨t,ht,slope⟩ := exists_hasDerivAt_eq_slope (fun x => entropy x (N-x))
    (fun x => log ((N-x)/x) / log 2) lt (fun x hx => (deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx => deriv x (Set.Ioo_subset_Icc_self hx))
  have unit : 1 ≤ t := ha.trans ht.1.le
  have pos : 0 < t := by linarith
  have low : 1 ≤ (N-t)/t := (one_le_div pos).mpr (by linarith [ht.2])
  have high : (N-t)/t ≤ N :=
    (div_le_self (by linarith [ht.2]) unit).trans (by linarith)
  rw [← (eq_div_iff (sub_pos.mpr lt).ne').mp slope]
  have nonneg := div_nonneg (log_nonneg low) h2.le
  refine ⟨mul_nonneg nonneg (sub_nonneg.mpr lt.le), (mul_le_of_le_one_right nonneg step).trans ?_⟩
  exact div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le low) high) h2.le

variable {n k : ℕ}

private theorem rounded_bounds (hk : 0 < k) (mid : 2*k ≤ n-1) :
    reference n k - 2 * (log ((n.choose 2 : ℝ) + 1) / log 2) ≤
      log ((n.choose 2).choose (n*k/2) : ℝ) / log 2 ∧
    log ((n.choose 2).choose (n*k/2) : ℝ) / log 2 ≤ reference n k := by
  have large : 2 ≤ n*k := (show 2 ≤ n by omega).trans (Nat.le_mul_of_pos_right n hk)
  have room : n*k ≤ n.choose 2 := by
    have h := Nat.mul_le_mul_left n mid
    rw [← Nat.two_mul_choose_two] at h
    linarith
  have one : (1:ℝ) ≤ ↑(n*k/2) := by exact_mod_cast (show 1 ≤ n*k/2 by omega)
  have low : (↑(n*k/2):ℝ) ≤ halfCost n k := by
    rw [halfCost,le_div_iff₀ (by norm_num)]
    exact_mod_cast (show n*k/2 * 2 ≤ n*k by omega)
  have step : halfCost n k - ↑(n*k/2) ≤ 1 := by
    rw [sub_le_iff_le_add,halfCost,div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n*k ≤ (1+n*k/2) * 2 by omega)
  have high : 2 * halfCost n k ≤ (n.choose 2:ℝ) := by
    rw [halfCost,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast room
  have round := entropy_round one low step high
  have le : n*k/2 ≤ n.choose 2 := by omega
  have bin := Lower.binomial (n*k/2) (n.choose 2 - n*k/2)
  rw [Nat.add_sub_of_le le,Nat.cast_sub le,Nat.cast_add,Nat.cast_one] at bin
  have pos : 0 < (n.choose 2:ℝ) := by exact_mod_cast (show 0 < n.choose 2 by omega)
  have err := div_le_div_of_nonneg_right
    (log_le_log pos (le_add_of_nonneg_right zero_le_one))
    (by positivity : 0 ≤ log 2)
  unfold reference
  constructor
  · linarith only [bin.2,round.2,err]
  · exact bin.1.trans (sub_nonneg.mp round.1)

theorem rounded_lower (hk : 0 < k) (mid : 2*k ≤ n-1) :
    reference n k - 2 * (log ((n.choose 2 : ℝ) + 1) / log 2) ≤
      log ((n.choose 2).choose (n*k/2) : ℝ) / log 2 :=
  (rounded_bounds hk mid).1

theorem rounded_upper (hk : 0 < k) (mid : 2*k ≤ n-1) :
    log ((n.choose 2).choose (n*k/2) : ℝ) / log 2 ≤ reference n k :=
  (rounded_bounds hk mid).2

end GraphCounting.Wilf.Insertion.Upper
