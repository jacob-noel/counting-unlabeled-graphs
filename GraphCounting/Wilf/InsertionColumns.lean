module

public import GraphCounting.Wilf.InsertionProduct
import Mathlib.Tactic.Ring

/-! # Symmetric columns for the fixed graph enumerator

Each marker contains a positive power of z. Modulo z^(D+1) the markers are
nilpotent, so the inverse of the cycle polynomial B₁ is an ordinary
polynomial in u. The two actions of its inverse are multiplication by
1/B₁(u) and 1/B₁(u⁻¹), respectively.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix Polynomial
variable {R ι : Type*} [CommRing R] {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- Multiplication by polynomials in u and in u⁻¹ commutes. -/
theorem act_forward (B H : R[X]) (f : Rows ι R) :
    act B (forward H f) = forward H (act B f) := by
  funext i j
  simp only [act, forward, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show i-(b:ℤ)+a = i+a-b by omega, mul_left_comm]

/-- Columns c₀ = 1 and cⱼ = uʲ + u⁻ʲ for j positive. -/
def basisColumns (n : ℕ) : Rows (Fin (n+1)) R :=
  fun i j => if i = j.val ∨ -i = j.val then 1 else 0

theorem basis_symmetric (n : ℕ) : Symmetric (basisColumns (R := R) n) := by
  intro i j
  simp [basisColumns, or_comm]

/-- With H = B₁⁻¹, these are the columns cⱼ H(u) H(u⁻¹). -/
def columns (n : ℕ) (H : R[X]) : Rows (Fin (n+1)) R :=
  act H (forward H (basisColumns n))

theorem columns_symmetric (n : ℕ) (H : R[X]) : Symmetric (columns n H) := by
  rw [columns, act_forward]
  exact symmetric_forward (basis_symmetric n) H

private theorem above {i : ℤ} (j : Fin (n+1)) (h : j.val < i) :
    basisColumns (R := R) n i j = 0 :=
  ite_eq_right (by omega)

/-- In B₁fⱼ the highest exponent is j and has coefficient one. -/
theorem normalized (n : ℕ) {B H : R[X]} (h : B * H = 1) (h0 : B.coeff 0 = 1) :
    D (columns n H) B = 1 := by
  have hH : H.coeff 0 = 1 := by
    have a := congrArg constantCoeff h
    simpa only [map_mul, constantCoeff_apply, h0, one_mul, map_one] using a
  rw [D, columns, ← act_mul, h, act_one]
  have tri : (window n (forward H (basisColumns n))).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [window, of_apply, forward_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [above j (by omega), mul_zero]
  rw [Matrix.det_of_isUpperTriangular tri]
  apply Finset.prod_eq_one
  intro i _
  rw [window, of_apply, forward_apply, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp [basisColumns, hH]
  · intro k _ hk
    rw [above i (by omega), mul_zero]

theorem factors_unit {x : Cycles σ → R} (hx : ∀ c, IsNilpotent (x c)) :
    IsUnit (factors x Finset.univ) := by
  apply IsUnit.prod_iff.mpr
  intro c _
  apply IsNilpotent.isUnit_one_sub
  obtain ⟨k, hk⟩ := hx c
  exact ⟨k, by rw [mul_pow, ← map_pow, hk, map_zero, zero_mul]⟩

/-- The contribution of the extra distance-zero pairs after comparison. -/
def outside (x : Cycles σ → R) : R := ∏ c, (1+(x c)^2)

theorem outside_unit {x : Cycles σ → R} (hx : ∀ c, IsNilpotent (x c)) :
    IsUnit (outside x) := by
  apply IsUnit.prod_iff.mpr
  intro c _
  apply IsNilpotent.isUnit_one_add
  obtain ⟨k, hk⟩ := hx c
  exact ⟨k, by rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow (by decide)]⟩

/-- Coefficient matrix of Ψ(u)cⱼ(u), with Ψ = B₂(u)/(B₁(u) B₁(u⁻¹)). -/
def symbolMatrix (x : Cycles σ → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  let H := Ring.inverse (factors x Finset.univ)
  let B₂ := factors (fun c => (x c)^2) Finset.univ
  window n (act (B₂ * H) (forward H (basisColumns n)))

/-- Equation (9.3) as a product over the actual unordered pair orbits. -/
theorem symbol_product [Fintype (PairOrbit σ)] {x : Cycles σ → R}
    (hx : ∀ c, IsNilpotent (x c)) :
    ∏ o, (1+orbitWeight x o) = (symbolMatrix x).det * Ring.inverse (outside x) := by
  let H := Ring.inverse (factors x Finset.univ)
  have hH : factors x Finset.univ * H = 1 := Ring.mul_inverse_cancel _ (factors_unit hx)
  have cmp := compare_squares (columns_symmetric n H) x
  have eq : (symbolMatrix x).det = D (columns n H) (factors (fun c => (x c)^2) Finset.univ) := by
    simp only [symbolMatrix, D, columns, H, act_mul]
  rw [eq, cmp, normalized n hH (factors_zero _ _), one_mul, mul_right_comm,
    show (∏ c, (1+(x c)^2)) * Ring.inverse (outside x) = 1 from
      Ring.mul_inverse_cancel _ (outside_unit hx), one_mul]

end GraphCounting.Wilf.Insertion
