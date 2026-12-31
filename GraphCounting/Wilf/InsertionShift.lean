module

public import GraphCounting.Wilf.InsertionRows

/-! # The twisted shift on the positive rows

The tail rows impose R(i+r) = x R(i) for each positive i in range.
An explicit correction matrix records the coefficient of each tail row,
so the argument works with arbitrary dependent rows over any commutative ring.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix Polynomial
variable {R ι : Type*} [CommRing R] {n r : ℕ}

/-- The cyclic shift U, with multiplier x on the last row. -/
def shift (r : ℕ) (x : R) : Matrix (Fin r) (Fin r) R :=
  .of fun i j => if i.val+1 < r then
    if j.val = i.val+1 then 1 else 0
  else if j.val = 0 then x else 0

theorem shift_mul (x : R) (M : Matrix (Fin r) ι R) (i : Fin r) (j : ι) :
    (shift r x * M) i j =
      if h : i.val+1 < r then M ⟨i.val+1, h⟩ j
      else x * M ⟨0, by omega⟩ j := by
  simp only [Matrix.mul_apply, shift, of_apply]
  split
  · next h =>
    have he (k : Fin r) : k.val = i.val+1 ↔ k = ⟨i.val+1, h⟩ :=
      ⟨fun t => Fin.ext t, fun t => by rw [t]⟩
    simp [he, ite_mul]
  · next h =>
    have he (k : Fin r) : k.val = 0 ↔ k = ⟨0, by omega⟩ :=
      ⟨fun t => Fin.ext t, fun t => by rw [t]⟩
    simp [he, ite_mul]

/-- The r consecutive positive rows after advancing k steps. -/
def positive (r : ℕ) (v : Rows ι R) (k : ℕ) : Matrix (Fin r) ι R :=
  .of fun i j => v (i.val+1+(k:ℤ)) j

/-- The last n-r rows of the new determinant. -/
def tail (n r : ℕ) (x : R) (v : Rows ι R) : Matrix (Fin (n-r)) ι R :=
  .of fun k j => v ((r:ℤ)+1+k.val) j - x * v (1+(k.val:ℤ)) j

private theorem advance (x : R) (v : Rows ι R) {k : ℕ} (hk : k < n-r) :
    ∃ E : Matrix (Fin r) (Fin (n-r)) R,
      positive r v (k+1) = shift r x * positive r v k + E * tail n r x v := by
  let E : Matrix (Fin r) (Fin (n-r)) R :=
    .of fun i l => if i.val+1 < r then 0 else if l = ⟨k,hk⟩ then 1 else 0
  refine ⟨E, ?_⟩
  ext i j
  rw [Matrix.add_apply, shift_mul, Matrix.mul_apply]
  by_cases h : i.val+1 < r
  · simp [h, E, positive, add_assoc, add_comm (k:ℤ)]
  · simp [E, h, positive, ite_mul, tail, add_assoc, add_comm (k:ℤ) 1]
    rw [show (i.val:ℤ) + (1 + (1 + k)) = r + (1 + (k:ℤ)) by omega]

/-- Moving through k rows implements the kth power of U modulo the tail. -/
theorem advance_pow (x : R) (v : Rows ι R) (k : ℕ) (hk : k ≤ n-r) :
    ∃ E : Matrix (Fin r) (Fin (n-r)) R,
      positive r v k = shift r x ^ k * positive r v 0 + E * tail n r x v := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨E, e⟩ := advance x v (show k < n-r from hk)
    obtain ⟨F, f⟩ := ih (by omega)
    refine ⟨shift r x * F + E, ?_⟩
    rw [e, f, pow_succ', Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_assoc, add_assoc]


/-- The polynomial B(U) acts on rows one through r. -/
theorem advance_polynomial (x : R) (v : Rows ι R) (B : R[X])
    (hd : B.natDegree ≤ n-r) :
    ∃ E : Matrix (Fin r) (Fin (n-r)) R,
      positive r (forward B v) 0 =
        aeval (shift r x) B * positive r v 0 + E * tail n r x v := by
  have move (k : Fin (B.natDegree+1)) := advance_pow (n := n) (r := r) x v k.val
    (le_trans (Nat.le_of_lt_succ k.isLt) hd)
  choose E he using move
  refine ⟨∑ k : Fin (B.natDegree+1), B.coeff k.val • E k, ?_⟩
  have expand : positive r (forward B v) 0 =
      ∑ k : Fin (B.natDegree+1), B.coeff k.val • positive r v k.val := by
    ext i j
    simp [positive, forward_apply, Matrix.sum_apply]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [expand, aeval_eq_sum_range' (Nat.lt_succ_self B.natDegree),
    ← Fin.sum_univ_eq_sum_range, Matrix.sum_mul, Matrix.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [he k, smul_add, Matrix.smul_mul, Matrix.smul_mul]


/-- Extend the change on positive rows by leaving the zeroth row alone. -/
def fixZero (T : Matrix (Fin r) (Fin r) R) : Matrix (Fin (r+1)) (Fin (r+1)) R :=
  .of fun i j => Fin.cases (if j = 0 then 1 else 0)
    (fun a => Fin.cases 0 (fun b => T a b) j) i

theorem det_fixZero (T : Matrix (Fin r) (Fin r) R) : (fixZero T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have sub : (fixZero T).submatrix Fin.succ Fin.succ = T := by
    ext i j
    simp [fixZero]
  simp [sub, show ∀ j, fixZero T 0 j = if j = 0 then 1 else 0 by intro j; simp [fixZero]]

/-- Make the zeroth forward sum first, then change the tail, then the
remaining positive rows. The first two triangular changes have determinant one. -/
theorem det_positive {B : R[X]} (hr : 0 < r) (fits : r + B.natDegree ≤ n)
    (h0 : B.coeff 0 = 1) (x : R) (v w : Rows (Fin (n+1)) R)
    (top : ∀ i : ℕ, i ≤ r → ∀ j, w i j = forward B v i j)
    (rest : ∀ i : ℕ, r < i → ∀ j, w i j = v i j - x * v ((i:ℤ)-r) j) :
    (window n w).det = (aeval (shift r x) B).det * (window n v).det := by
  let u : Rows (Fin (n+1)) R := fun i j => if i = 0 then forward B v 0 j else v i j
  have du : (window n u).det = (window n v).det := by
    apply det_forward (r := 0) B h0 (by omega)
    · intro i hi j
      simp [u, show i = 0 by omega]
    · intro i hi j
      simp [u, hi.ne']
  let z : Rows (Fin (n+1)) R := fun i j => if i ≤ r then u i j else w i j
  have dz : (window n z).det = (window n u).det := by
    apply det_tail x hr
    · intro i hi j
      simp [z, hi]
    · intro i hi j
      simp [z, u, hi.not_ge, rest i hi, show i ≠ 0 by omega, show (i:ℤ)-r ≠ 0 by omega]
  obtain ⟨E, he⟩ := advance_polynomial (n := n) (r := r) x v B (by omega)
  let Q : Matrix (Fin (r+1)) (Fin (n-r)) R := .of fun i k => Fin.cases 0 (fun a => E a k) i
  rw [← du, ← dz, ← det_fixZero (aeval (shift r x) B)]
  apply det_initial_block (by omega) z w _ Q
  · intro i j
    cases i using Fin.cases with
    | zero =>
      simp [fixZero, Q, ite_mul]
      simpa [z, u] using top 0 (Nat.zero_le _) j
    | succ i =>
      have pos (a : Fin r) : z a.succ.val j = v ((a.val:ℤ)+1) j := by
        simp [z, u, show (a.val:ℤ)+1 ≤ r by omega, show (a.val:ℤ)+1 ≠ 0 by omega]
      have endRow (a : Fin (n-r)) : z ((r:ℤ)+1+a.val) j = tail n r x v a j := by
        have h := rest (r+1+a.val) (by omega) j
        simp only [Nat.cast_add, Nat.cast_one] at h
        rw [show (r:ℤ)+1+a.val-r = 1+a.val by omega] at h
        exact (ite_eq_right (by omega)).trans h
      rw [top _ (by omega), Fin.sum_univ_succ]
      simp only [fixZero, Q, of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul,
        zero_add, pos, endRow]
      simpa only [Matrix.add_apply, Matrix.mul_apply, positive, of_apply, Nat.cast_zero,
        add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one] using congrArg (fun M => M i j) he
  · intro i hi j
    simp [z, hi.not_ge]

end GraphCounting.Wilf.Insertion
