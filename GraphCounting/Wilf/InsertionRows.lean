module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-! # Triangular and block changes of rows for cycle insertion

A determinant uses only rows 0 through n of a two-sided coefficient family.
The upper and lower operations below are applied before taking any quotient
by the unchanged rows. The block lemma then allows equality modulo those rows.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix Polynomial
variable {R ι : Type*} [CommRing R] {n r : ℕ}

/-- An integer row index allows negative powers in a Laurent column. -/
abbrev Rows (ι R : Type*) := ℤ → ι → R

/-- The finite coefficient window used in the determinant. -/
def window (n : ℕ) (v : Rows ι R) : Matrix (Fin (n+1)) ι R :=
  .of fun i j => v i.val j

/-- The row coefficient after multiplying by B(u⁻¹). -/
def forward (B : R[X]) (v : Rows ι R) : Rows ι R :=
  fun i j => B.sum fun k b => b * v (i + k) j

theorem forward_apply (B : R[X]) (v : Rows ι R) (i : ℤ) (j : ι) :
    forward B v i j =
      ∑ k ∈ Finset.range (B.natDegree+1), B.coeff k * v (i + k) j :=
  Polynomial.sum_over_range B (fun _ => zero_mul _)

/-- Replacing a prefix by the forward sums is unit upper triangular. -/
theorem det_forward (B : R[X]) (h0 : B.coeff 0 = 1)
    (fits : r + B.natDegree ≤ n) (v w : Rows (Fin (n+1)) R)
    (top : ∀ i : ℕ, i ≤ r → ∀ j, w i j = forward B v i j)
    (rest : ∀ i : ℕ, r < i → ∀ j, w i j = v i j) :
    (window n w).det = (window n v).det := by
  let T : Matrix (Fin (n+1)) (Fin (n+1)) R := .of fun i j =>
    if i.val ≤ r then
      ∑ k ∈ Finset.range (B.natDegree+1), if j.val = i.val+k then B.coeff k else 0
    else if i = j then 1 else 0
  have tri : T.IsUpperTriangular := by
    intro i j h
    change j < i at h
    have hv : j.val < i.val := h
    simp only [T, of_apply]
    split
    · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
    · exact ite_eq_right (by omega)
  have diag (i) : T i i = 1 := by
    simp [T, h0]
  have mul : window n w = T * window n v := by
    ext i j
    simp only [Matrix.mul_apply, window, T, of_apply]
    by_cases hi : i.val ≤ r
    · simp only [hi, ite_true, top i.val hi, forward_apply, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      let a : Fin (n+1) := ⟨i.val+k, by omega⟩
      have iff (b : Fin (n+1)) : b.val = i.val+k ↔ b = a :=
        ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
      simp [ite_mul, iff, a]
    · simp [hi, rest i.val (by omega)]
  rw [mul, Matrix.det_mul, Matrix.det_of_isUpperTriangular tri]
  simp [diag]

/-- The lower change subtracts x times the row r places before it.
The cutoff r keeps row zero out of this operation. -/
theorem det_tail (x : R) (hr : 0 < r) (v w : Rows (Fin (n+1)) R)
    (top : ∀ i : ℕ, i ≤ r → ∀ j, w i j = v i j)
    (rest : ∀ i : ℕ, r < i → ∀ j, w i j = v i j - x * v ((i:ℤ)-r) j) :
    (window n w).det = (window n v).det := by
  let prev (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-r, by omega⟩
  let T : Matrix (Fin (n+1)) (Fin (n+1)) R := .of fun i j =>
    (if i = j then 1 else 0) - if r < i.val ∧ prev i = j then x else 0
  have tri : T.IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hp : (prev i).val = i.val-r := rfl
    simp [T, show i ≠ j by omega, show prev i ≠ j by omega]
  have diag (i) : T i i = 1 := by
    have hp : (prev i).val = i.val-r := rfl
    simp [T, show ¬ (r < i.val ∧ prev i = i) by omega]
  have mul : window n w = T * window n v := by
    ext i j
    simp only [Matrix.mul_apply, window, T, of_apply, sub_mul, Finset.sum_sub_distrib]
    by_cases hi : r < i.val
    · simp [hi, ite_mul, rest i.val hi, prev, Int.ofNat_sub hi.le]
    · simp [hi, ite_mul, top i.val (by omega)]
  rw [mul, Matrix.det_mul, Matrix.det_of_isLowerTriangular T tri]
  simp [diag]


/-- A change P to the first r+1 rows multiplies the determinant by det P
even if each of these rows also changes by a combination of the tail rows. -/
theorem det_initial_block (hr : r ≤ n) (v w : Rows (Fin (n+1)) R)
    (P : Matrix (Fin (r+1)) (Fin (r+1)) R) (Q : Matrix (Fin (r+1)) (Fin (n-r)) R)
    (top : ∀ (i : Fin (r+1)) j, w i.val j =
      (∑ k, P i k * v k.val j) + ∑ k, Q i k * v ((r:ℤ)+1+k.val) j)
    (rest : ∀ i : ℕ, r < i → ∀ j, w i j = v i j) :
    (window n w).det = P.det * (window n v).det := by
  let e : Fin (r+1) ⊕ Fin (n-r) ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (by omega))
  let reindexRows (u : Rows (Fin (n+1)) R) := (window n u).submatrix e e
  have mul : reindexRows w = fromBlocks P Q 0 1 * reindexRows v := by
    ext i j
    rcases i with i | i
    · simpa only [reindexRows, Matrix.mul_apply, Fintype.sum_sum_type,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, submatrix_apply, window,
        of_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
        Nat.cast_add, Nat.cast_one] using top i (e j)
    · simp [reindexRows, Matrix.mul_apply, Fintype.sum_sum_type,
        window, e]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      simpa [e] using rest (r+1+i.val) (by omega) (e j)
  have h := congrArg Matrix.det mul
  simpa only [reindexRows, det_submatrix_equiv_self, det_mul, det_fromBlocks_zero₂₁,
    det_one, mul_one] using h

end GraphCounting.Wilf.Insertion
