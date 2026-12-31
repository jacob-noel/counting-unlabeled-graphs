module

public import GraphCounting.Wilf.InsertionStripFactors

/-! # The uniform estimate for all types and sides

Evaluate the full-cost polynomial at the square root of t₁. Only the
single positions outside the strips pay the additional factor 1+t₁.
The position count, including all nonsingleton orbits, remains exactly N.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Real
open scoped Classical
variable {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool} {t : ℝ}

private theorem outside_le (side : Cycles σ → Bool) (o : PairOrbit σ) {u : ℝ} (hu : 0 ≤ u) :
    outFactor side (√u) o ≤ 1 + u ^ size o := by
  refine Quotient.inductionOn o ?_
  rintro ⟨⟨v,w⟩,ne⟩
  change outFactor side (√u) (pairClass σ v w ne) ≤ 1 + u ^ size (pairClass σ v w ne)
  rw [outFactor_pair]
  split
  · rw [pow_mul, sq_sqrt hu]
  · have eq : ((√u)^size (pairClass σ v w ne))^2 = u^size (pairClass σ v w ne) := by
      rw [← pow_mul, mul_comm, pow_mul, sq_sqrt hu]
    nlinarith [sq_nonneg ((√u)^size (pairClass σ v w ne) - 1)]

namespace Window

variable (h : Window a t)
include h

theorem column_le (v : AllColumns side a) :
    colFactor v (√(t^theta)) ≤ ((1+t)^theta)^a := by
  rw [colFactor, sq_sqrt (rpow_nonneg h.pos.le _)]
  split
  · exact h.same
  · exact h.mixed

private theorem outside_weight (side : Cycles σ → Bool) (o : PairOrbit σ) :
    outFactor side (√(t^theta)) o ≤
      (if size o = 1 then 1 + t^theta else 1) * ((1+t)^theta)^(size o) := by
  have ht := h.pos
  have hu := rpow_nonneg ht.le theta
  refine (outside_le side o hu).trans ?_
  split
  · next eq =>
    rw [eq, pow_one, pow_one]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_rpow (by linarith) (by norm_num [theta]))
  · next ne =>
    have ge : (2:ℝ) ≤ size o := by
      exact_mod_cast (show 2 ≤ size o by have := size_pos o; omega)
    rw [one_mul, ← rpow_mul_natCast ht.le, ← rpow_mul_natCast (by positivity)]
    simpa only [one_rpow] using add_rpow_le_rpow_add zero_le_one ht.le
      (show 1 ≤ theta*(size o:ℝ) by unfold theta; linarith)

private theorem single_weight (n : ℕ) : (1+t^theta)^(4*n*a) ≤ (2:ℝ)^(12*n) := by
  have ht := h.pos
  have hu := rpow_nonneg ht.le theta
  calc
    _ ≤ (exp (t^theta))^(4*n*a) :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp (t^theta)) _
    _ ≤ exp (8*n) := by
      rw [← exp_natCast_mul, exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h.weighted (Nat.cast_nonneg (α := ℝ) n)]
    _ ≤ _ := by
      rw [← rpow_natCast, rpow_def_of_pos (by norm_num), exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

theorem all_patterns (side : Cycles σ → Bool) :
    (∑ P : Pattern side a, (√(t^theta))^patternCost P) ≤
      (2:ℝ)^(12*n) * ((1+t)^theta)^(n.choose 2) := by
  have ha := Nat.zero_lt_of_lt h.two
  have ht := h.pos
  let j : Fin a := ⟨0,ha⟩
  let b := (1+t)^theta
  have hb : 0 ≤ b := rpow_nonneg (by linarith) _
  let u := t^theta
  have hu : 0 ≤ u := rpow_nonneg ht.le _
  rw [pattern_product side j]
  have cols : (∏ v : AllColumns side a, colFactor v (√u)) ≤
      b ^ (Fintype.card (AllColumns side a) * a) := by
    rw [mul_comm _ a, pow_mul, ← card_univ, ← prod_const]
    apply prod_le_prod₀ _ (fun v _ => h.column_le v)
    intro v _
    unfold colFactor
    split
    · exact Z_nonneg _ (sq_nonneg _)
    · exact mul_nonneg (Z_nonneg _ zero_le_one) (by positivity)
  have outside : (∏ o : Outside side a, outFactor side (√u) o.val) ≤
      (2:ℝ)^(12*n) * b ^ (∑ o : Outside side a, size o.val) := by
    refine (prod_le_prod₀ (fun o _ => by unfold outFactor; positivity)
      (fun o _ => h.outside_weight side o.val)).trans ?_
    rw [prod_mul_distrib, ← prod_filter, prod_const, prod_pow_eq_pow_sum]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) (singles side ha)).trans (h.single_weight n))
      (by positivity)
  rw [← size_partition side a, pow_add, mul_left_comm]
  exact mul_le_mul cols outside (prod_nonneg fun o _ => by unfold outFactor; positivity)
    (by positivity)

/-- Every retained pattern contributes at least t₁^(nk/2). -/
theorem retained (side : Cycles σ → Bool) (k : ℕ) :
    (#{P : Pattern side a | patternCost P ≤ n*k} : ℝ) ≤
      (2:ℝ)^(12*n) * (((1+t)^(n.choose 2)) / t^((n:ℝ)*k/2))^theta := by
  have ht := h.pos
  let q := √(t^theta)
  have hq : 0 < q := sqrt_pos_of_pos (rpow_pos_of_pos ht _)
  have le : q ≤ 1 := sqrt_le_one.mpr (rpow_le_one ht.le h.unit (by norm_num [theta]))
  have low : (#{P : Pattern side a | patternCost P ≤ n*k} : ℝ) * q^(n*k) ≤
      ∑ P : Pattern side a, q ^ patternCost P := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity))
    exact fun P mem => pow_le_pow_of_le_one hq.le le (mem_filter.mp mem).2
  have root : (t^((n:ℝ)*k/2))^theta = q^(n*k) := by
    unfold q
    rw [sqrt_eq_rpow, ← rpow_mul_natCast (by positivity), ← rpow_mul ht.le,
      ← rpow_mul ht.le]
    push_cast
    ring_nf
  rw [div_rpow (by positivity) (by positivity), root, ← mul_div_assoc,
    le_div_iff₀ (by positivity), ← rpow_natCast_mul (by positivity), mul_comm (↑(n.choose 2) : ℝ),
    rpow_mul_natCast (by positivity)]
  exact low.trans (h.all_patterns side)

end Window

end GraphCounting.Wilf.Insertion.Strip
