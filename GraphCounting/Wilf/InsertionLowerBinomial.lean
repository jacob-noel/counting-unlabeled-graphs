module

public import GraphCounting.Wilf.InsertionStripSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Entropy and integer ranks (§§11.4, 12.3)

Adding available edges or nonedges can only increase the entropy.
In the binomial expansion with odds x/y the largest summand is at x.
The number of terms then bounds the loss in passing to a binary rank.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Lower

open Real Finset Strip

theorem entropy_comm (x y : ℝ) : entropy x y = entropy y x := by
  rw [entropy, entropy, add_comm x y, add_comm (_ * _)]

theorem entropy_scale {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    entropy (t*x) (t*y) = t * entropy x y := by
  rw [entropy, entropy, ← mul_add, mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne']
  ring

theorem entropy_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun u => entropy u y) (log (1+y/x) / log 2) x := by
  have d := hasDerivAt_id' x
  have sum := d.add_const y
  have first := (sum.div d hx.ne').log (show (x+y)/x ≠ 0 by positivity)
  have second := (sum.div_const y).log (show (x+y)/y ≠ 0 by positivity)
  convert ((d.mul first).add (second.const_mul y)).div_const (log 2) using 1
  · rfl
  rw [show 1+y/x = (x+y)/x by field_simp]
  dsimp
  have : 0 < x+y := by positivity
  field_simp
  ring

private theorem entropy_left {y : ℝ} (hy : 0 < y) :
    MonotoneOn (fun x => entropy x y) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (entropy_deriv hx hy).continuousAt.continuousWithinAt)
    (f' := fun x => log (1+y/x) / log 2) ?_ ?_
  · exact fun _ hx => (entropy_deriv (interior_subset hx) hy).hasDerivWithinAt
  · intro x hx
    have pos : 0 < x := interior_subset hx
    exact div_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))
      (log_nonneg (by norm_num))

theorem entropy_mono {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x ≤ u) (hv : y ≤ v) :
    entropy x y ≤ entropy u v := by
  refine (entropy_left hy hx (hx.trans_le hu) hu).trans ?_
  dsimp
  rw [entropy_comm u y, entropy_comm u v]
  exact entropy_left (hx.trans_le hu) hy (hy.trans_le hv) hv

private def binTerm (x y i : ℕ) : ℝ := (((x:ℝ)/y)^i) * ((x+y).choose i : ℝ)

private theorem bin_step {x y : ℕ} (hy : 0 < y) (i : ℕ) :
    binTerm x y (i+1) * ((i:ℝ)+1) * y =
      binTerm x y i * (↑(x+y-i):ℝ) * x := by
  have pos : (0:ℝ) < y := by exact_mod_cast hy
  have step := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (x+y) i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at step
  rw [binTerm, binTerm, pow_succ, mul_assoc _ _ ((i:ℝ)+1), step]
  field_simp

private theorem bin_peak {x y : ℕ} (hy : 0 < y) {i : ℕ} (hi : i ≤ x+y) :
    binTerm x y i ≤ binTerm x y x := by
  have step := bin_step (x := x) hy
  have pos (j : ℕ) : 0 < ((j:ℝ)+1)*y := by positivity
  have nonneg (j : ℕ) : 0 ≤ binTerm x y j := by unfold binTerm; positivity
  rcases le_total i x with h | h
  · suffices ∀ j, i ≤ j → j ≤ x → binTerm x y i ≤ binTerm x y j from this x h le_rfl
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      refine (ih (by omega)).trans (le_of_mul_le_mul_right ?_ (pos j))
      have ge : (j+1)*y ≤ (x+y-j)*x := by
        rw [Nat.mul_comm (x+y-j)]
        exact Nat.mul_le_mul (by omega) (by omega)
      rw [← mul_assoc (binTerm x y (j+1)), step, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ge) (nonneg j)
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans (le_of_mul_le_mul_right ?_ (pos j)) (ih (by omega))
      have le : (x+y-j)*x ≤ (j+1)*y := by
        rw [Nat.mul_comm (j+1)]
        exact Nat.mul_le_mul (by omega) (by omega)
      rw [← mul_assoc, step, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (nonneg j)

private theorem bin_sum (x y : ℕ) :
    ∑ i ∈ range (x+y+1), binTerm x y i = ((x:ℝ)/y+1)^(x+y) := by
  simp only [add_pow, one_pow, mul_one, binTerm]

private theorem entropy_log {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    entropy x y * log 2 = log (((x:ℝ)/y+1)^(x+y)) - log (((x:ℝ)/y)^x) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h : (x:ℝ)/y + 1 = (x+y)/y := by field_simp
  rw [entropy, div_mul_cancel₀ _ h2.ne', h, log_pow, log_pow,
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  push_cast
  ring

/-- The two-sided binomial estimate. Both log terms and entropy are
written in bits after division by log 2. -/
theorem binomial (x y : ℕ) :
    log ((x+y).choose x) / log 2 ≤ entropy x y ∧
    entropy x y ≤ log ((x+y).choose x) / log 2 + log (↑(x+y+1:ℕ)) / log 2 := by
  rcases x.eq_zero_or_pos with h | hx
  · subst x
    have := log_nonneg (x := (y:ℝ)+1) (by simp)
    simp [entropy, div_nonneg this (show 0 ≤ log 2 by positivity)]
  rcases y.eq_zero_or_pos with h | hy
  · subst y
    have := log_nonneg (x := (x:ℝ)+1) (by simp)
    simp [entropy, div_nonneg this (show 0 ≤ log 2 by positivity)]
  have peak : 0 < (x+y).choose x := Nat.choose_pos (by omega)
  have pos : 0 < binTerm x y x := by unfold binTerm; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [div_le_iff₀ h2, ← add_div, le_div_iff₀ h2, entropy_log hx hy, ← bin_sum]
  have lower : binTerm x y x ≤ ∑ i ∈ range (x+y+1), binTerm x y i :=
    single_le_sum (f := binTerm x y) (fun _ _ => by unfold binTerm; positivity)
      (mem_range.mpr (by omega))
  have upper : ∑ i ∈ range (x+y+1), binTerm x y i ≤
      (↑(x+y+1:ℕ):ℝ) * binTerm x y x := by
    refine (sum_le_sum (fun i hi => bin_peak (x := x) hy (by have h := mem_range.mp hi; omega))).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have lo := log_le_log pos lower
  have up := log_le_log (pos.trans_le lower) upper
  rw [binTerm, log_mul (by positivity) (by positivity)] at lo
  rw [log_mul (by positivity) pos.ne', binTerm, log_mul (by positivity) (by positivity)] at up
  constructor <;> linarith only [lo,up]

theorem size_upper (x : ℕ) (hx : 0 < x) : log x / log 2 ≤ x.size := by
  have h : (x:ℝ) < 2^x.size := by exact_mod_cast Nat.lt_size_self x
  rw [div_le_iff₀ (by positivity : 0 < log 2), ← log_pow]
  exact log_le_log (by positivity) h.le

theorem size_lower (x : ℕ) (hx : 0 < x) : (↑(x.size-1):ℝ) ≤ log x / log 2 := by
  have h : (2:ℝ)^(x.size-1) ≤ x := by
    exact_mod_cast Nat.lt_size.mp (by have := Nat.size_pos.mpr hx; omega : x.size-1 < x.size)
  rw [le_div_iff₀ (by positivity : 0 < log 2), ← log_pow]
  exact log_le_log (by positivity) h

/-- Fixed-length binary width of the ranks strictly below a positive x. -/
theorem rank_width {x : ℕ} (hx : 0 < x) :
    2^(x.size-1) ≤ x ∧ x < 2^(x.size-1+1) := by
  have := Nat.size_pos.mpr hx
  exact ⟨Nat.lt_size.mp (by omega), Nat.size_le.mp (by omega)⟩

theorem rank_log {x : ℕ} (hx : 0 < x) : x.size - 1 = x.log2 := by
  rw [Nat.log2_eq_log_two]
  exact le_antisymm (Nat.le_log_of_pow_le (by decide) (rank_width hx).1)
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hx.ne' (rank_width hx).2))

def width (T m : ℕ) := ((T.choose 2).choose m).size - 1

/-- Flooring loses at most one further bit. There are at most n²
summands when T ≤ n and n is positive. -/
theorem floor_loss {n T m : ℕ} (hn : 0 < n) (hT : T ≤ n) (hm : m ≤ T.choose 2) :
    entropy m (↑(T.choose 2 - m) : ℝ) ≤ (width T m : ℝ) + 1 + 2*n.size := by
  have h := (binomial m (T.choose 2 - m)).2
  rw [Nat.add_sub_of_le hm] at h
  have terms : T.choose 2 + 1 ≤ n^2 := by
    have h := Nat.two_mul_choose_two T
    nlinarith [Nat.mul_le_mul hT hT, Nat.mul_le_mul_left T (Nat.sub_le T 1)]
  refine h.trans (add_le_add ?_ ?_)
  · have hp := Nat.choose_pos hm
    have := Nat.size_pos.mpr hp
    rw [width, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
    exact size_upper _ hp
  · have e : log (↑(T.choose 2 + 1:ℕ)) ≤ log ((n:ℝ)^2) :=
      log_le_log (by positivity) (by exact_mod_cast terms)
    rw [log_pow, Nat.cast_ofNat] at e
    exact (div_le_div_of_nonneg_right e (by positivity : 0 ≤ log 2)).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (size_upper n hn) (by norm_num))

end GraphCounting.Wilf.Insertion.Lower
