module

public import GraphCounting.Wilf.QueryVolume
import Mathlib.Tactic.Ring

/-! # Finite bounds for the two padding intervals

Bertrand's bound enters twice in estimating the period M. The exponent
in d is 204 + 408r(r+2). A nonempty split uses at most 1026 M³K²
as its largest order for the capped sum, so taking the common interval
gives at most 1026³ M⁶K⁴ for one split.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Markers Markers.ClassPairs

variable {r d M K B J : ℕ}

def scaleConstant (r : ℕ) := 4*r*boxConstant^2

def rowConstant (r : ℕ) := 2 * scaleConstant r ^ 2

def periodConstant (r : ℕ) :=
  scaleConstant r * (2 * rowConstant r ^ (r+2))^r

def periodDegree (r : ℕ) := 204 + 408*(r+2)*r

private theorem scale_bound (r : ℕ) (hb : B ≤ boxBound d) :
    scale r B ≤ scaleConstant r * d^204 := by
  apply (Nat.mul_le_mul_left (4*r) (Nat.pow_le_pow_left hb 2)).trans_eq
  rw [scaleConstant, boxBound, mul_pow, ← pow_mul, ← mul_assoc]

theorem period_bound (hr : 0 < r) (hB : 0 < B) (hb : B ≤ boxBound d) :
    period r B ≤ periodConstant r * d^(periodDegree r) := by
  have hp : rowPrime r B ≤ rowConstant r * d^408 := by
    refine (rowPrime_spec hr hB).2.2.trans ?_
    apply (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (scale_bound r hb) 2)).trans_eq
    rw [rowConstant, mul_pow, ← pow_mul, ← mul_assoc]
  have pair : rowPrime r B * columnPrime r B ≤
      (2 * rowConstant r ^ (r+2)) * d^(408*(r+2)) := by
    calc
      _ ≤ rowPrime r B * (2 * rowPrime r B ^ (r+1)) :=
        Nat.mul_le_mul_left _ (columnPrime_spec hr hB).2.2
      _ = 2 * rowPrime r B ^ (r+2) := by rw [mul_left_comm, ← pow_succ']
      _ ≤ 2 * (rowConstant r * d^408) ^ (r+2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
      _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]
  apply (Nat.mul_le_mul (scale_bound r hb) (Nat.pow_le_pow_left pair r)).trans_eq
  rw [periodConstant, periodDegree, mul_pow, ← pow_mul, pow_add d 204, mul_mul_mul_comm]

/-- The exact endpoints are 256(J+1)² and 256(J+1)² + 2J. -/
theorem interval_bound (hJ : 0 < J) : Capped.start J + 2*J ≤ 1026 * J^2 := by
  have h := Nat.pow_le_pow_left (show J+1 ≤ 2*J by omega) 2
  rw [mul_pow] at h
  unfold Capped.start
  have := Nat.le_self_pow (by decide : 2 ≠ 0) J
  omega

theorem order_bound (hm : 0 < M) (hk : 0 < K) :
    Capped.lastOrder M (M*K) ≤ 1026 * M^3 * K^2 := by
  apply (Nat.mul_le_mul_left M (interval_bound (Nat.mul_pos hm hk))).trans_eq
  ring

theorem single_split {J : ℕ} (hJ : 0 < J) (hm : 0 < M) (hk : 0 < K)
    (h : J ≤ Capped.lastOrder M (M*K)) :
    Capped.start J + 2*J ≤ 1026^3 * M^6 * K^4 := by
  have bound := h.trans (order_bound hm hk)
  apply (interval_bound hJ).trans
  apply (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left bound 2)).trans_eq
  ring

def capDegree (r : ℕ) := periodDegree r * 3 + 204

/-- The extra unit covers an empty query list, including r = 0. -/
def capConstant (r : ℕ) :=
  1026 * periodConstant r ^ 3 * (r*boxConstant)^2 + 1

def capBound (r d : ℕ) := capConstant r * d^(capDegree r)

theorem capBound_pos (r : ℕ) (hd : 0 < d) : 0 < capBound r d :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hd)

/-- The cap is either the actual sum of the counts or zero when the
shifted sizes are invalid. No feasibility test is required here. -/
theorem shifted_cap (B : ℕ) (S K : Fin r → ℕ) (hk : ∀ i, K i ≤ boxBound d) :
    cap B S K ≤ r*boxConstant*d^102 := by
  have h : cap B S K ≤ ∑ i, K i := by
    unfold cap
    split <;> simp
  apply h.trans
  apply (sum_le_sum (s := univ) (f := K) (g := fun _ => boxBound d) fun i _ => hk i).trans_eq
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, boxBound, mul_assoc]

theorem request_bound {n : ℕ} {p : ℕ × ℕ}
    (hm : 0 < M) (hM : M ≤ periodConstant r * d^(periodDegree r))
    (hk : K ≤ r*boxConstant*d^102) (h : p ∈ Capped.layerQueries n K M) :
    p.1 ≤ capBound r d := by
  have pos : 0 < K := by
    by_contra! hz
    simp [Capped.layerQueries, Nat.eq_zero_of_le_zero hz] at h
  apply (Capped.layerOrder_le h).trans
  apply (order_bound hm pos).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left hM 3))
    (Nat.pow_le_pow_left hk 2)).trans
  rw [mul_pow, mul_pow (r * boxConstant), ← pow_mul, ← pow_mul,
    ← mul_assoc 1026, mul_mul_mul_comm]
  unfold capBound capDegree capConstant
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

def graphDegree (r : ℕ) := capDegree r * 2

def graphConstant (r : ℕ) := 1026 * capConstant r ^ 2

def graphBound (r d : ℕ) := graphConstant r * d^(graphDegree r)

theorem degree_eq (r : ℕ) : graphDegree r = 2448*r^2 + 4896*r + 1632 := by
  unfold graphDegree capDegree periodDegree
  ring

theorem degree_le (hr : 0 < r) : graphDegree r ≤ 8976*r^2 := by
  rw [degree_eq]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  omega

/-- One maximum suffices for all splits, including all their shifts. -/
theorem common_interval {l : List (ℕ × ℕ)} (hd : 0 < d)
    (h : ∀ p ∈ l, p.1 ≤ capBound r d) :
    Capped.start (Capped.cutoff l) + 2*Capped.cutoff l ≤ graphBound r d := by
  have le := Capped.cutoff_le (capBound_pos r hd) h
  apply (interval_bound (Capped.cutoff_pos _)).trans
  apply (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left le 2)).trans_eq
  rw [capBound, graphBound, graphConstant, graphDegree, mul_pow, ← pow_mul, ← mul_assoc]

theorem input_bound {a ℓ ξ : ℕ} (hd : d ≤ a * ℓ^ξ) :
    graphBound r d ≤ graphConstant r * a^(graphDegree r) * ℓ^(ξ * graphDegree r) := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd (graphDegree r))).trans_eq
  rw [mul_pow, ← pow_mul, ← mul_assoc]

end GraphCounting.Wilf.Query
