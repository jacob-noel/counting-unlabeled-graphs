module

public import GraphCounting.Wilf.InsertionUpperIncidence

/-! # The representative-weight sum of Proposition 12.2

At one representative per cycle the exponents contributed by the two
choices of an orbit add up to its incidence count. The exceptional
orbits are precisely where this gives less than two.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Finset Real Strip
open scoped Classical

variable {n k : ℕ} {σ : Equiv.Perm (Fin n)} {t : ℝ}
    (side : Cycles σ → Bool)

/-- K, the number of marks at the chosen representatives. -/
def marksAt (G : Fixed σ) := ∑ c, Cost.charge n (side c) (cycleDegree G.val c)

def contributes (o : PairOrbit σ) (e : Prop) := ∑ c, orbitCharge side c o e

theorem both_choices (o : PairOrbit σ) :
    contributes side o False + contributes side o True = incidences o := by
  rw [contributes, contributes, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold orbitCharge
  cases side c <;> simp

def weight (t : ℝ) (o : PairOrbit σ) :=
  (√t)^contributes side o False + (√t)^contributes side o True

/-- At least two incidences give the factor 1+t. When both exponents
are positive the estimate goes through 2√t. -/
theorem weight_le (ht : 0 ≤ t) (le : t ≤ 1) (o : PairOrbit σ) (h : 2 ≤ incidences o) :
    weight side t o ≤ 1+t := by
  let q := √t
  have hq : 0 ≤ q := sqrt_nonneg _
  have uq : q ≤ 1 := sqrt_le_one.mpr le
  have bound {r : ℕ} (hr : 2 ≤ r) : q^r ≤ t :=
    (pow_le_pow_of_le_one hq uq hr).trans_eq (sq_sqrt ht)
  have small {r : ℕ} (hr : 0 < r) : q^r ≤ q :=
    (pow_le_pow_of_le_one hq uq (show 1 ≤ r from hr)).trans_eq (pow_one _)
  have eq := both_choices side o
  unfold weight
  by_cases zero : contributes side o False = 0
  · rw [zero, pow_zero]
    exact add_le_add le_rfl (bound (by omega))
  by_cases one : contributes side o True = 0
  · rw [one, pow_zero, add_comm]
    exact add_le_add le_rfl (bound (by omega))
  · refine (add_le_add (small (by omega)) (small (by omega))).trans ?_
    have sq : q^2 = t := sq_sqrt ht
    nlinarith [sq_nonneg (1-q)]

theorem all_weights [Fintype (PairOrbit σ)] (t : ℝ) :
    (∑ G : Fixed σ, (√t)^marksAt side G) = ∏ o, weight side t o := by
  let w (o : PairOrbit σ) (e : Prop) := (√t)^contributes side o e
  have h (o) : weight side t o = ∑ e, w o e := by
    rw [← Equiv.sum_comp Equiv.propEquivBool.symm, Fintype.sum_bool]
    simp [Equiv.propEquivBool, weight, w, add_comm]
  simp_rw [h]
  rw [Fintype.prod_sum w]
  refine Fintype.sum_equiv (fixedGraphEquiv σ) _ _ fun G => ?_
  simp only [w, prod_pow_eq_pow_sum, contributes, marksAt, charge_by_orbit]
  rw [sum_comm]
  rfl

theorem incidence_bound (ht : 0 ≤ t) (le : t ≤ 1) :
    (∑ G : Fixed σ, (√t)^marksAt side G) ≤
      2^(n-count σ) * (√(1+t))^(count σ * (n-1)) := by
  let := Fintype.ofFinite (PairOrbit σ)
  rw [all_weights]
  have bound (o : PairOrbit σ) :
      weight side t o ≤ if incidences o < 2 then 2 else 1+t := by
    split
    · have small (i : ℕ) := pow_le_one₀ (sqrt_nonneg t) (sqrt_le_one.mpr le) (n := i)
      unfold weight
      linarith [small (contributes side o False),small (contributes side o True)]
    · next h => exact weight_le side ht le o (le_of_not_gt h)
  refine (prod_le_prod₀ (fun _ _ => by unfold weight; positivity) (fun o _ => bound o)).trans ?_
  rw [prod_ite, prod_const, prod_const]
  simp only [not_lt]
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num) exceptional_bound) _
    (by positivity) (by positivity)
  have ord := ordinary_bound (σ := σ)
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_sqrt.mpr (by linarith)) ord)
  rw [pow_mul, sq_sqrt (by positivity)]

theorem marks_bound {S : Finset ℕ} (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)
    (G : Fixed σ)
    (pass : ∀ c, cycleDegree G.val c ∈ Cost.sideSet n S (side c)) :
    marksAt side G ≤ count σ * k := by
  rw [marksAt, count, ← smul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨mem,eq⟩ := mem_filter.mp (pass c)
  rw [← eq, Cost.charge_high]
  exact bound _ mem

theorem side_bound {S : Finset ℕ} (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)
    (ht : 0 ≤ t) (le : t ≤ 1) :
    ((∑ G : Fixed σ with Cost.total G.val (side ∘ classOf σ) ≤ n*k,
      ∏ c, indicator side S c (cycleDegree G.val c) : ℕ) : ℝ) * (√t)^(count σ * k) ≤
        2^(n-count σ) * (√(1+t))^(count σ * (n-1)) := by
  refine le_trans ?_ (incidence_bound side ht le)
  rw [Nat.cast_sum, sum_mul]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => by positivity))
  intro G _
  simp only [indicator, prod_boole, mem_univ, true_implies]
  split
  · next pass =>
    rw [Nat.cast_one, one_mul]
    exact pow_le_pow_of_le_one (sqrt_nonneg _) (sqrt_le_one.mpr le) (marks_bound side bound G pass)
  · simp

omit side in
theorem cycle_count_le (σ : Equiv.Perm (Fin n)) : count σ ≤ n := by
  rw [count, ← card_univ, card_eq_sum_ones]
  exact (sum_le_sum fun c _ => cycleLen_pos c).trans_eq (sum_cycleLen σ)

omit side in
theorem all_sides (σ : Equiv.Perm (Fin n)) {S : Finset ℕ}
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) (ht : 0 < t) (le : t ≤ 1) :
    (passingFixed S σ : ℝ) ≤
      2^n * (((√(1+t))^(n-1)) / (√t)^k)^(count σ) := by
  rw [← sum_patterns (blockSize n k) σ bound]
  simp_rw [group_fixed]
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity),
    ← pow_mul, ← pow_mul, Nat.mul_comm k, Nat.mul_comm (n-1), Nat.cast_sum, sum_mul]
  refine (sum_le_sum fun s _ => side_bound s bound ht.le le).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, count,
    Nat.add_sub_of_le (cycle_count_le σ)]

omit side in
theorem incidence_scale (hk : 0 < k) (mid : 2*k ≤ n-1) :
    (√(1+odds n k))^(n-1) / (√(odds n k))^k = (2:ℝ)^(reference n k/n) := by
  have hn : 0 < n := by omega
  have pos := (block_window hk mid).pos
  apply (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp
  rw [div_pow, ← rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity),
    reference_power hk mid, ← pow_mul, Nat.mul_comm (n-1) n, ← Nat.two_mul_choose_two,
    pow_mul, sq_sqrt (by positivity), ← pow_mul, sqrt_eq_rpow,
    ← rpow_mul_natCast pos.le, halfCost]
  push_cast
  ring_nf

omit side in
/-- The bound on the number of admissible fixed graphs, before Burnside averaging. -/
theorem fixed_bound (σ : Equiv.Perm (Fin n)) {S : Finset ℕ} (hk : 0 < k) (mid : 2*k ≤ n-1)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    (passingFixed S σ : ℝ) ≤ 2^n * ((2:ℝ)^(reference n k/n))^(count σ) := by
  have h := block_window hk mid
  rw [← incidence_scale hk mid]
  exact all_sides σ bound h.pos h.unit

end GraphCounting.Wilf.Insertion.Upper
