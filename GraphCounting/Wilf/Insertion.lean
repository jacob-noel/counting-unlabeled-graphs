module

public import GraphCounting.Wilf.InsertionShift
import Mathlib.Tactic.Ring

/-! # Cycle insertion for the fixed-graph determinant

Lemma 9.1. The entry in row i is the ith Laurent coefficient. Only finitely
many coefficients are read, so it suffices to give the columns as functions
on integer exponents. There is no hypothesis of independence on the columns.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix Polynomial
variable {R ι : Type*} [CommRing R] {n r : ℕ}

/-- Ordinary polynomial multiplication on Laurent coefficient columns. -/
def act (B : R[X]) (f : Rows ι R) : Rows ι R :=
  fun i j => B.sum fun k b => b * f (i - k) j

theorem act_monomial (k : ℕ) (a : R) (f : Rows ι R) (i : ℤ) (j : ι) :
    act (monomial k a) f i j = a * f (i-k) j :=
  Polynomial.sum_monomial_index a _ (zero_mul _)

theorem act_one (f : Rows ι R) : act 1 f = f := by
  funext i j
  rw [← Polynomial.monomial_zero_one, act_monomial]
  simp

theorem act_add (B C : R[X]) (f : Rows ι R) (i : ℤ) (j : ι) :
    act (B+C) f i j = act B f i j + act C f i j :=
  Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem act_mul (B C : R[X]) (f : Rows ι R) :
    act (B*C) f = act B (act C f) := by
  funext i j
  induction B using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_mul, act_add, hp, hq, act_add]
  | monomial k a =>
    rw [act_monomial]
    induction C using Polynomial.induction_on' with
    | add P Q hp hq => rw [mul_add, act_add, hp, hq, act_add, mul_add]
    | monomial l b =>
      rw [Polynomial.monomial_mul_monomial, act_monomial, act_monomial,
        Nat.cast_add, sub_add_eq_sub_sub, mul_assoc]

/-- Inserting a cycle subtracts a shifted copy of the old rows. -/
def insertRows (r : ℕ) (x : R) (v : Rows ι R) : Rows ι R :=
  fun i j => v i j - x * v (i-r) j

theorem act_insert (r : ℕ) (x : R) (B : R[X]) (f : Rows ι R) :
    act ((1-C x * X^r)*B) f = insertRows r x (act B f) := by
  rw [act_mul, sub_eq_add_neg, C_mul_X_pow_eq_monomial, ← map_neg]
  funext i j
  rw [act_add, act_monomial, act_one, neg_mul]
  exact (sub_eq_add_neg _ _).symm

/-- Symmetry of the columns means f(u⁻¹) = f(u). -/
def Symmetric (f : Rows ι R) : Prop := ∀ i j, f (-i) j = f i j

/-- Reflection is restored by multiplying by B(u⁻¹). -/
theorem symmetric_forward {f : Rows ι R} (hf : Symmetric f) (B : R[X]) :
    Symmetric (forward B (act B f)) := by
  intro i j
  simp only [forward, act, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show -i + (l:ℤ) - k = -(i+k-l) by omega, hf, mul_left_comm]

theorem forward_insert (B : R[X]) (r : ℕ) (x : R) (v : Rows ι R) :
    forward B (insertRows r x v) = insertRows r x (forward B v) := by
  funext i j
  simp only [insertRows, forward, Polynomial.sum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show i - (r:ℤ) + k = i + k - r by omega, mul_sub, mul_left_comm x]

/-- The reversal J on the indices 0 through r. -/
def reversal (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  .of fun i j => if i.rev = j then 1 else 0

theorem det_insert (hr : 0 < r) (x : R) {B : R[X]} (h0 : B.coeff 0 = 1)
    (fits : r + B.natDegree ≤ n) (v : Rows (Fin (n+1)) R)
    (hs : Symmetric (forward B v)) :
    (window n (insertRows r x v)).det = (window n v).det *
      (1 - x • reversal (R := R) r).det * (aeval (shift r x) B).det := by
  let z := insertRows r x v
  let s := forward B v
  let w : Rows (Fin (n+1)) R := fun i j => if i ≤ r then s i j else z i j
  let t : Rows (Fin (n+1)) R := fun i j => if i ≤ r then forward B z i j else z i j
  have dt : (window n t).det = (window n z).det := by
    apply det_forward B h0 fits
    · intro i hi j
      simp [t, hi]
    · intro i hi j
      simp [t, hi.not_ge]
  have dw : (window n w).det = (aeval (shift r x) B).det * (window n v).det := by
    apply det_positive hr fits h0
    · intro i hi j
      simp [w, s, hi]
    · intro i hi j
      simp [w, z, insertRows, hi.not_ge]
  have h : (window n t).det = (1 - x • reversal (R := R) r).det * (window n w).det := by
    apply det_initial_block (r := r) (by omega) w t _ 0
    · intro i j
      have hp (k : Fin (r+1)) : w k.val j = s k.val j := by
        simp [w, Nat.le_of_lt_succ k.isLt]
      have hi : (i.val:ℤ) ≤ r := by omega
      have rev : (i.val:ℤ) - r = -(i.rev.val:ℤ) := by rw [Fin.val_rev]; omega
      simp only [t, hi, ite_true, z, forward_insert, insertRows, hp, rev, hs _ j,
        Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, reversal, of_apply,
        smul_eq_mul, sub_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, one_mul,
        Finset.sum_sub_distrib]
      simp [s]
    · intro i hi j
      simp [t, w, hi.not_ge]
  rw [← dt, h, dw]
  ring

/-- The determinant of the first n+1 rows of B(u)f. -/
def D (f : Rows (Fin (n+1)) R) (B : R[X]) : R := (window n (act B f)).det

/-- Lemma 9.1 (cycle insertion), equation (9.1). -/
theorem cycle_insertion {f : Rows (Fin (n+1)) R} (hf : Symmetric f)
    (hr : 0 < r) (hrn : r ≤ n) (x : R) {B : R[X]}
    (hd : B.natDegree ≤ n-r) (h0 : B.coeff 0 = 1) :
    D f ((1-C x * X^r)*B) = D f B * (1 - x • reversal (R := R) r).det *
      (aeval (shift r x) B).det := by
  unfold D
  rw [act_insert]
  exact det_insert hr x h0 (by omega) _ (symmetric_forward hf B)

end GraphCounting.Wilf.Insertion
