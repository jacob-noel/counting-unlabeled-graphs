module

public import GraphCounting.Wilf.InsertionColumns
import Mathlib.Algebra.Ring.GeomSum

/-! # Bounding the Laurent exponents in (9.4)

After adjoining the edge-end marker z, each polynomial in the positive
direction is a polynomial in zu, and each one in the negative direction
is a polynomial in z/u. Truncating in z bounds both exponent ranges.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Polynomial Insertion Finset
variable {A : Type} [CommRing A]

/-- Scaling the argument of a polynomial by z. -/
def scale (z : A) : A[X] →ₐ[A] A[X] := aeval (C z * X)

theorem scale_term (z a : A) (k : ℕ) :
    scale z (C a * X^k) = C (a*z^k) * X^k := by
  simp [scale, mul_pow, map_mul, mul_assoc]

theorem scale_coeff (z : A) (P : A[X]) (k : ℕ) :
    (scale z P).coeff k = P.coeff k * z^k := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, scale_term, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all

theorem scale_bound {z : A} {D : ℕ} (hz : z^(D+1) = 0) (P : A[X])
    {k : ℕ} (hk : k ∈ (scale z P).support) : k ≤ D := by
  by_contra! lt
  exact (Polynomial.mem_support_iff.mp hk)
    (by rw [scale_coeff, pow_eq_zero_of_le lt hz, mul_zero])

/-- A geometric sum, including the constant term, is the actual inverse. -/
theorem inverse_sum {x : A} {D : ℕ} (hx : x^(D+1) = 0) :
    Ring.inverse (1-x) = ∑ i ∈ range (D+1), x^i := by
  have hu := IsNilpotent.isUnit_one_sub (show IsNilpotent x from ⟨_, hx⟩)
  apply hu.mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ hu, mul_neg_geom_sum, hx, sub_zero]

theorem inverse_product {ι : Type} [Fintype ι] {f : ι → A} (hu : ∀ i, IsUnit (f i)) :
    Ring.inverse (∏ i, f i) = ∏ i, Ring.inverse (f i) := by
  have hp : IsUnit (∏ i, f i) := IsUnit.prod_iff.mpr fun i _ => hu i
  apply hp.mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ hp, ← prod_mul_distrib]
  exact (prod_eq_one (fun i _ => Ring.mul_inverse_cancel _ (hu i))).symm

variable {n D : ℕ} {σ : Equiv.Perm (Fin n)} {z : A}

def mark (z : A) (x : Cycles σ → A) (c : Cycles σ) := x c * z ^ cycleLen c

theorem mark_nil (hz : z^(D+1) = 0) (x : Cycles σ → A) (c : Cycles σ) :
    mark z x c ^ (D+1) = 0 := by
  rw [mark, mul_pow, ← pow_mul, mul_comm (cycleLen c), pow_mul, hz,
    zero_pow (cycleLen_pos c).ne', mul_zero]

theorem scaled_factors (z : A) (x : Cycles σ → A) :
    factors (mark z x) univ = scale z (factors x univ) := by
  simp only [factors, _root_.map_prod, map_sub, map_one, scale_term, mark]

theorem scaled_inverse (hz : z^(D+1) = 0) (x : Cycles σ → A) :
    ∃ Q, Ring.inverse (factors (mark z x) univ) = scale z Q := by
  let term (c : Cycles σ) : A[X] := C (mark z x c) * X^cycleLen c
  have nil (c) : term c ^ (D+1) = 0 := by
    unfold term
    rw [mul_pow, ← map_pow, mark_nil hz, map_zero, zero_mul]
  refine ⟨∏ c, ∑ j ∈ range (D+1), (C (x c) * X^cycleLen c)^j, ?_⟩
  change Ring.inverse (∏ c, (1-term c)) = _
  rw [inverse_product (fun c => IsNilpotent.isUnit_one_sub ⟨_, nil c⟩), _root_.map_prod]
  refine prod_congr rfl fun c _ => ?_
  rw [inverse_sum (nil c), _root_.map_sum]
  simp only [_root_.map_pow, scale_term, term, mark]

end GraphCounting.Wilf.Fourier
