module

public import GraphCounting.Wilf.FourierRows
public import GraphCounting.Wilf.FourierScale
import Mathlib.Tactic.Ring

/-! # Applying the finite grid to the reflected matrix

Expand the numerator times the positive reciprocal as P, and the negative
reciprocal as Q. A term of P(u) Q(1/u) shifts a symmetric column by k−l.
Because both degrees are at most D, the shift is between −D and D.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Finset Insertion LaurentPolynomial
variable {A : Type} [CommRing A] {n h D : ℕ} [Fact h.Prime] (g : Grid h A)

/-- Each pair of nonzero opposite frequencies occurs once. -/
def basis (A : Type) [CommRing A] (j : ℕ) : LaurentPolynomial A :=
  if j = 0 then 1 else T j + T (-j : ℤ)

theorem shifted (k i : ℤ) (j : Fin (n+1)) :
    (T k * basis A j.val).coeff i = basisColumns n (i-k) j := by
  simp only [basis, basisColumns]
  split
  · rename_i hz
    simp only [hz, mul_one, T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> first | rfl | omega
  · rw [mul_add, ← T_add, ← T_add]
    simp only [T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      add_apply, Finsupp.single_apply]
    split_ifs <;> first | omega | simp

def kernel (i : Fin (n+1)) (t : ZMod h) (j : Fin (n+1)) : A :=
  g.point (t * -(i.val : ZMod h)) * g.evaluate t (basis A j.val)

theorem shifted_mean (wide : D + 2*n < h) (i j : Fin (n+1)) {k l : ℕ}
    (hk : k ≤ D) (hl : l ≤ D) :
    g.mean (fun t => (g.point t ^ k * g.point (-t) ^ l) * kernel g i t j) =
      basisColumns n (i.val - (k : ℤ) + l) j := by
  have b := g.coefficient (T ((k : ℤ)-l) * basis A j.val) i.val (by
    intro m hm
    rw [Finsupp.mem_support_iff, shifted, basisColumns] at hm
    split at hm
    · omega
    · exact (hm rfl).elim)
  rw [shifted, show (i.val : ℤ) - (k-l) = i.val - (k : ℤ) + l by omega] at b
  refine Eq.trans (congrArg g.mean (funext fun t => ?_)) b
  rw [map_mul, Grid.evaluate_T, Grid.power, Grid.power, ← g.at_add,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast, kernel, neg_mul, mul_sub, sub_eq_add_neg]
  simp only [Int.cast_natCast]
  ac_rfl

open Polynomial in
theorem window_mean (wide : D + 2*n < h) (P Q : A[X])
    (hp : ∀ k ∈ P.support, k ≤ D) (hq : ∀ l ∈ Q.support, l ≤ D)
    (i j : Fin (n+1)) :
    window n (act P (forward Q (basisColumns n))) i j =
      g.mean (fun t => (P.eval (g.point t) * Q.eval (g.point (-t))) * kernel g i t j) := by
  simp only [window, Matrix.of_apply, act, forward, eval_eq_sum, Polynomial.sum_def]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Grid.mean_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Grid.mean_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← shifted_mean g wide i j (hp k hk) (hq l hl), ← mul_assoc,
    mul_comm (P.coeff k * Q.coeff l), ← Grid.mean_mul]
  apply congrArg g.mean
  funext t
  ac_rfl


/-- The cycle contribution to the Laurent symbol at a grid point. -/
def rowFactor (r : ℕ) (v : A) (t : ZMod h) : A :=
  (1-v^2*g.point t^r) * _root_.Ring.inverse (1-v*g.point t^r) *
    _root_.Ring.inverse (1-v*g.point (-t)^r)

variable {σ : Equiv.Perm (Fin n)} {z : A}

open Polynomial in
private theorem eval_reciprocal (hz : z^(D+1) = 0) (x : Cycles σ → A) (a : A) :
    (_root_.Ring.inverse (factors (mark z x) univ)).eval a =
      ∏ c, _root_.Ring.inverse (1-mark z x c * a ^ cycleLen c) := by
  have hu := factors_unit (σ := σ) (x := mark z x) (fun c => ⟨_, mark_nil hz x c⟩)
  let f (c : Cycles σ) := 1-mark z x c * a ^ cycleLen c
  have units (c) : IsUnit (f c) := by
    apply IsNilpotent.isUnit_one_sub
    exact ⟨D+1, by rw [mul_pow, mark_nil hz, zero_mul]⟩
  have eq : (factors (mark z x) univ).eval a = ∏ c, f c := by
    simp [factors, f, eval_prod]
  apply (hu.map (evalRingHom a)).mul_right_inj.mp
  change (factors (mark z x) univ).eval a * _ = (factors (mark z x) univ).eval a * _
  rw [← eval_mul, _root_.Ring.mul_inverse_cancel _ hu, eval_one, eq]
  exact (by rw [← prod_mul_distrib]; exact
    (prod_eq_one fun c _ => _root_.Ring.mul_inverse_cancel _ (units c)).symm :
    1 = (∏ c, f c) * ∏ c, _root_.Ring.inverse (f c))

open Polynomial in
/-- The actual matrix of (9.3) is the row mean in (9.4). -/
theorem symbol_mean (hz : z^(D+1) = 0) (wide : D + 2*n < h) (x : Cycles σ → A)
    (i j : Fin (n+1)) :
    symbolMatrix (mark z x) i j =
      g.mean (fun t => (∏ c, rowFactor g (cycleLen c) (mark z x c) t) * kernel g i t j) := by
  let P := factors (fun c => (mark z x c)^2) univ
  let H := _root_.Ring.inverse (factors (mark z x) univ)
  obtain ⟨Q, hQ⟩ := scaled_inverse hz x
  have p : P = scale z (factors (fun c => x c * mark z x c) univ) := by
    rw [← scaled_factors]
    have eq : (fun c => (mark z x c)^2) = mark z (fun c => x c * mark z x c) := by
      funext c
      simp only [mark]; ring
    rw [← eq]
  have hP : ∀ k ∈ (P * H).support, k ≤ D := by
    dsimp only [H]
    rw [p, hQ, ← map_mul]
    exact fun _ hk => scale_bound hz _ hk
  have hH : ∀ k ∈ H.support, k ≤ D := by
    dsimp only [H]
    rw [hQ]
    exact fun _ hk => scale_bound hz _ hk
  refine (window_mean g wide (P*H) H hP hH i j).trans (congrArg g.mean ?_)
  funext t
  rw [eval_mul]
  dsimp only [H]
  rw [eval_reciprocal hz, eval_reciprocal hz]
  simp only [P, factors, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
    rowFactor, prod_mul_distrib]

end GraphCounting.Wilf.Fourier
