module

public import GraphCounting.Wilf.FourierGrid
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Coefficient extraction from a finite grid

The character indexed by the difference of the two exponents selects
one coefficient. This is used both for the Laurent rows in §9 and for
the degree filters in §§10 and 11.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Grid

open Finset LaurentPolynomial
variable {A : Type} [CommRing A] {h : ℕ} [Fact h.Prime] (g : Grid h A)

/-- Evaluation is a ring map even when the coefficient ring has zero divisors. -/
def character (j : ZMod h) : Multiplicative ℤ →* A where
  toFun m := g.point (j * (m.toAdd : ℤ))
  map_one' := by change g.point (j * ((0 : ℤ) : ZMod h)) = 1; simp [g.at_zero]
  map_mul' a b := by
    change g.point (j * ((a.toAdd + b.toAdd : ℤ) : ZMod h)) = _
    rw [Int.cast_add, mul_add, g.at_add]

def evaluate (j : ZMod h) : LaurentPolynomial A →ₐ[A] A :=
  AddMonoidAlgebra.lift A A ℤ (g.character j)

theorem evaluate_sum (j : ZMod h) (f : LaurentPolynomial A) :
    g.evaluate j f = ∑ k ∈ f.coeff.support, g.point (j*k) * f.coeff k := by
  rw [evaluate, AddMonoidAlgebra.lift_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

@[simp] theorem evaluate_T (j : ZMod h) (k : ℤ) :
    g.evaluate j (T k) = g.point (j*k) := by
  rw [evaluate, T, AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index, one_smul]
  · rfl
  · exact zero_smul _ _

@[simp] theorem evaluate_C (j : ZMod h) (a : A) : g.evaluate j (C a) = a := by
  rw [C_eq_algebraMap, AlgHom.commutes]; rfl

theorem isolate {k i : ℤ} (small : (k-i).natAbs < h) (c : A) :
    g.mean (fun j => g.point (j * (-i)) * (g.point (j*k) * c)) =
      if k = i then c else 0 := by
  have test : ((↑(k-i) : ZMod h) = 0) ↔ k = i := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun hd => sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by simpa using small)), fun he => by rw [he, sub_self]; exact dvd_zero _⟩
  have combine (j : ZMod h) :
      g.point (j * (-i)) * (g.point (j*k) * c) = g.point (j * (↑(k-i) : ZMod h)) * c := by
    rw [← mul_assoc, ← g.at_add, ← mul_add, Int.cast_sub, sub_eq_add_neg, add_comm]
  simp_rw [combine]
  rw [mean_mul, orthogonal]
  simp only [test, ite_mul, one_mul, zero_mul]

/-- Equation (9.4) applied to the whole product Ψ cⱼ. The bound is
on every exponent of the product after shifting by the row index. -/
theorem coefficient (f : LaurentPolynomial A) (i : ℤ)
    (small : ∀ k ∈ f.coeff.support, (k-i).natAbs < h) :
    g.mean (fun j => g.point (j * (-i)) * g.evaluate j f) = f.coeff i := by
  simp_rw [evaluate_sum, mul_sum]
  rw [mean_sum]
  refine (sum_congr rfl (fun k hk => g.isolate (small k hk) (f.coeff k))).trans ?_
  by_cases hi : i ∈ f.coeff.support
  · simp [hi]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

end GraphCounting.Wilf.Fourier.Grid
