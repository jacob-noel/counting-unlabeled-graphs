module

public import GraphCounting.Wilf.PairPhases
public import GraphCounting.Wilf.InsertionCircuits
public import GraphCounting.Wilf.InsertionDistances
import Mathlib.Tactic.Ring

/-! # Inserting all cycles of the vertex permutation

The phase enumeration from Part I indexes the actual unordered pair orbits.
The two determinant factors account for the new slots, with just one extra
factor per vertex cycle. The columns remain fixed in the comparison of
the products for the given and squared weights.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix Polynomial
variable {R : Type*} [CommRing R] {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- The cycle polynomial of a partial set of cycles, using a marker per cycle. -/
def factors (x : Cycles σ → R) (S : Finset (Cycles σ)) : R[X] :=
  ∏ c ∈ S, (1 - C (x c) * X^(cycleLen c))

theorem factors_zero (x : Cycles σ → R) (S : Finset (Cycles σ)) :
    (factors x S).coeff 0 = 1 := by
  rw [factors, coeff_zero_prod]
  apply Finset.prod_eq_one
  intro c _
  simp [coeff_X_pow, (cycleLen_pos c).ne]

theorem factors_degree (x : Cycles σ → R) (S : Finset (Cycles σ)) :
    (factors x S).natDegree ≤ ∑ c ∈ S, cycleLen c := by
  apply (natDegree_prod_le _ _).trans
  refine Finset.sum_le_sum (fun c _ => (natDegree_sub_le _ _).trans ?_)
  rw [natDegree_one, max_eq_right (Nat.zero_le _)]
  exact natDegree_C_mul_X_pow_le _ _

/-- Weight of a phase between different cycles, symmetric in its endpoints. -/
def between (x : Cycles σ → R) (a b : Cycles σ) : R :=
  let g := (cycleLen a).gcd (cycleLen b)
  (x b)^(cycleLen a/g) * (x a)^(cycleLen b/g)

theorem between_comm (x : Cycles σ → R) (a b : Cycles σ) :
    between x a b = between x b a := by
  simp [between, Nat.gcd_comm, mul_comm]

/-- The diameter has degree one, all other distances have degree two. -/
def phaseWeight (x : Cycles σ → R) (c d : Cycles σ) (i : Fin (slots c d)) : R :=
  if c = d then if 2*(i.val+1) = cycleLen c then x c else (x c)^2
  else between x c d

def pairFactor (x : Cycles σ → R) (c d : Cycles σ) : R :=
  ∏ i : Fin (slots c d), (1 - phaseWeight x c d i)

private theorem distances_prod {r : ℕ} (hr : 0 < r) (x : R) :
    (∏ i ∈ Finset.range (r/2), (1 - if 2*(i+1) = r then x else x^2)) =
      (1-x^2)^((r-1)/2) * (1-x)^((r+1)%2) := by
  have sub (m : ℕ) (h : 2*m < r) :
      (∏ i ∈ Finset.range m, (1 - if 2*(i+1) = r then x else x^2)) = (1-x^2)^m := by
    conv_rhs => rw [← Finset.card_range m, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      rw [ite_eq_right (by omega)]
  by_cases h : r%2 = 0
  · rw [show r/2 = (r-1)/2+1 by omega, Finset.prod_range_succ, sub _ (by omega),
      ite_eq_left (by omega), show (r+1)%2 = 1 by omega, pow_one]
  · rw [sub _ (by omega), show (r-1)/2 = r/2 by omega, show (r+1)%2 = 0 by omega,
      pow_zero, mul_one]

theorem reversal_factor (x : Cycles σ → R) (c : Cycles σ) :
    (1 - x c • reversal (R := R) (cycleLen c)).det = (1-(x c)^2)*pairFactor x c c := by
  rw [det_reversal (cycleLen_pos c)]
  unfold pairFactor
  simp only [phaseWeight, ite_true]
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - if 2*(i+1) = cycleLen c then x c else (x c)^2)]
  simp only [slots, lt_self_iff_false, ite_false, ite_true, distances_prod (cycleLen_pos c)]

theorem cross_factor (x : Cycles σ → R) (a b : Cycles σ) (h : a ≠ b) :
    pairFactor x a b * pairFactor x b a =
      (1-between x a b)^((cycleLen a).gcd (cycleLen b)) := by
  simp only [pairFactor, phaseWeight, h, Ne.symm h, ite_false, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rcases h.lt_or_gt with lt | lt
  · simp [slots, Ne.symm h, lt, lt.not_gt]
  · simp [slots, h, lt, lt.not_gt, between_comm x b a, Nat.gcd_comm (cycleLen b)]

theorem shifted_factors (x : Cycles σ → R) (a : Cycles σ) (S : Finset (Cycles σ)) :
    (aeval (shift (cycleLen a) (x a)) (factors x S)).det =
      ∏ b ∈ S, (1-between x a b)^((cycleLen a).gcd (cycleLen b)) := by
  induction S using Finset.cons_induction with
  | empty => simp [factors]
  | cons b S hb ih =>
    rw [factors, Finset.prod_cons, aeval_mul, det_mul, ← factors, ih, Finset.prod_cons,
      map_sub, map_one, map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def,
      det_cross (cycleLen_pos a)]
    rfl


/-- At every stage the product contains exactly the slots within the
cycles inserted so far. -/
theorem partial_product {f : Rows (Fin (n+1)) R} (hf : Symmetric f) (x : Cycles σ → R)
    (S : Finset (Cycles σ)) :
    D f (factors x S) = D f 1 * (∏ c ∈ S, (1 - (x c)^2)) *
      ∏ c ∈ S, ∏ d ∈ S, pairFactor x c d := by
  induction S using Finset.cons_induction with
  | empty => simp [factors]
  | cons c S hc ih =>
    have total : cycleLen c + (∑ d ∈ S, cycleLen d) ≤ n := by
      rw [← Finset.sum_cons hc]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _) (f := cycleLen)).trans_eq (sum_cycleLen σ)
    have deg := factors_degree x S
    have cross : (aeval (shift (cycleLen c) (x c)) (factors x S)).det =
        (∏ d ∈ S, pairFactor x c d) * ∏ d ∈ S, pairFactor x d c := by
      rw [shifted_factors, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun d hd => (cross_factor x c d
        (fun e => hc (e.symm ▸ hd))).symm
    rw [factors, Finset.prod_cons, ← factors, cycle_insertion hf (cycleLen_pos c)
      (by omega) _ (by omega) (factors_zero _ _), reversal_factor, cross, ih]
    simp only [Finset.prod_cons, Finset.prod_mul_distrib]
    ring

/-- The cycle factors written on the original set of pair orbits. -/
def orbitWeight (x : Cycles σ → R) (o : PairOrbit σ) : R :=
  let s := (slotEquiv σ).symm o
  phaseWeight x s.1.1 s.1.2 s.2

theorem weight_slot (x : Cycles σ → R) (s : Slot σ) :
    orbitWeight x (slotEquiv σ s) = phaseWeight x s.1.1 s.1.2 s.2 := by
  unfold orbitWeight
  rw [Equiv.symm_apply_apply]

variable [Fintype (PairOrbit σ)]

/-- Equation (9.2), before the choice of columns. It applies to either
the original or the squared markers. -/
theorem orbit_product {f : Rows (Fin (n+1)) R} (hf : Symmetric f) (x : Cycles σ → R) :
    D f (factors x Finset.univ) = D f 1 * (∏ c, (1 - (x c)^2)) *
      ∏ o, (1 - orbitWeight x o) := by
  rw [partial_product hf, ← Equiv.prod_comp (slotEquiv σ) (fun o => 1 - orbitWeight x o)]
  simp only [weight_slot, Fintype.prod_sigma, Fintype.prod_prod_type,
    pairFactor]

omit [Fintype (PairOrbit σ)] in
theorem orbitWeight_sq (x : Cycles σ → R) (o : PairOrbit σ) :
    orbitWeight (fun c => (x c)^2) o = (orbitWeight x o)^2 := by
  simp only [orbitWeight, phaseWeight, between]
  split
  · split <;> rfl
  · rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    simp [Nat.mul_comm]

/-- No determinants are canceled. Each minus factor for a squared marker
is the product of its original minus and plus factors. -/
theorem compare_squares {f : Rows (Fin (n+1)) R} (hf : Symmetric f) (x : Cycles σ → R) :
    D f (factors (fun c => (x c)^2) Finset.univ) =
      D f (factors x Finset.univ) * (∏ c, (1+(x c)^2)) * ∏ o, (1+orbitWeight x o) := by
  rw [orbit_product hf, orbit_product hf]
  have fac (a : R) : 1-a^2 = (1-a)*(1+a) := by ring
  simp_rw [orbitWeight_sq, fac]
  simp only [Finset.prod_mul_distrib]
  ring

end GraphCounting.Wilf.Insertion
