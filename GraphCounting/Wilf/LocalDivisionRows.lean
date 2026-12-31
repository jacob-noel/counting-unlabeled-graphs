module

public import GraphCounting.Wilf.LocalDivisionPrefix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Splitting an averaged determinant one row at a time

In §9.3 the point chosen in a row is shared by all its columns. Different
rows choose their points independently. A partial choice leaves a matrix
of the same size, with the untouched rows still at their means.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision

open Finset Matrix

variable {n : ℕ} {A β : Type} [CommRing A] [Fintype β]

/-- The normalization is usually the inverse of the grid size. -/
def meanRows (c : A) (v : Fin n → β → Fin n → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => c * ∑ y, v i y j

def chosenRows (v : Fin n → β → Fin n → A) (y : Fin n → β) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i => v i (y i)

def partialRows (c : A) (v : Fin n → β → Fin n → A) (u : List β) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i => if h : i.val < u.length then v i u[i.val] else meanRows c v i

omit [Fintype β] in
private theorem det_row_sums (v : Fin n → β → Fin n → A) (s : Fin n → Finset β) :
    (Matrix.of fun i j => ∑ y ∈ s i, v i y j).det =
      ∑ y ∈ Fintype.piFinset s, (chosenRows v y).det := by
  have h := (Matrix.detRowAlternating (n := Fin n) (R := A)).toMultilinearMap.map_sum_finset
    (α := fun _ => β) v s
  simp_rw [← Finset.sum_apply]
  exact h

omit [Fintype β] in
private theorem det_scaled_sum (c : A) (v : Fin n → β → Fin n → A)
    (s : Fin n → Finset β) :
    (Matrix.of fun i j => c * ∑ y ∈ s i, v i y j).det =
      ∑ y ∈ Fintype.piFinset s, c^n * (chosenRows v y).det := by
  rw [← mul_sum, ← det_row_sums]
  simpa only [Matrix.of_apply, prod_const, card_univ, Fintype.card_fin] using
    Matrix.det_mul_column (fun _ => c) (Matrix.of fun i j => ∑ y ∈ s i, v i y j)

/-- Multilinearity gives one independent grid choice per row. -/
theorem det_meanRows (c : A) (v : Fin n → β → Fin n → A) :
    (meanRows c v).det = ∑ y, c^n * (chosenRows v y).det := by
  rw [meanRows, det_scaled_sum, Fintype.piFinset_univ]

private def options (n : ℕ) (u : List β) (i : Fin n) : Finset β :=
  if h : i.val < u.length then {u[i.val]} else univ

private theorem choices [DecidableEq β] (u : List β) (hu : u.length ≤ n) :
    Fintype.piFinset (options n u) =
      {y ∈ (univ : Finset (Fin n → β)) | (List.ofFn y).take u.length = u} := by
  ext y
  rw [Fintype.mem_piFinset, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h
    refine List.ext_getElem (by simp [min_eq_left hu]) fun k _ hk => ?_
    have hx := h ⟨k, hk.trans_le hu⟩
    simp only [options, dite_eq_left hk, mem_singleton] at hx
    simpa only [List.getElem_take, List.getElem_ofFn] using hx
  · intro e i
    unfold options
    split
    · rename_i hi
      have h := (List.getElem_of_eq e.symm hi).symm
      simpa only [List.getElem_take, List.getElem_ofFn, mem_singleton] using h
    · exact mem_univ _

private theorem count_chosen (k : ℕ) (hk : k ≤ n) :
    #{i : Fin n | i.val < k} = k := by
  rcases hk.eq_or_lt with rfl | lt
  · simp
  · have set : {i ∈ (univ : Finset (Fin n)) | i.val < k} = Iio (⟨k,lt⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    rw [set, Fin.card_Iio]

/-- The normalized prefix determinant equals the sum over precisely the
complete tuples with this prefix. In particular, singular matrices cause
no exception. -/
theorem det_partialRows [DecidableEq β] (c : A) (v : Fin n → β → Fin n → A)
    (u : List β) (hu : u.length ≤ n) :
    c^u.length * (partialRows c v u).det =
      ∑ y : Fin n → β with (List.ofFn y).take u.length = u,
        c^n * (chosenRows v y).det := by
  let scale (i : Fin n) := if i.val < u.length then c else 1
  have total : ∏ i, scale i = c^u.length := by
    simp [scale, prod_ite, count_chosen _ hu]
  have each (i j : Fin n) : scale i * partialRows c v u i j =
      c * ∑ y ∈ options n u i, v i y j := by
    simp only [scale, partialRows, meanRows, Matrix.of_apply, options]
    split <;> simp_all
  rw [← total, ← Matrix.det_mul_column]
  simp_rw [each]
  rw [det_scaled_sum, choices u hu]

omit [Fintype β] in
/-- At a full tuple, extract the common determinant from the cycle factors.
Here g is the grid kernel, a the outside factors and f the row factors
of the individual cycles. This is the product step in (10.1). -/
theorem separate_cycles {C : Type} [Fintype C] (c : A) (a : C → A)
    (g : Fin n → β → Fin n → A) (f : C → β → A) (y : Fin n → β) :
    (∏ k, a k) * (c^n *
      (chosenRows (fun i t j => (∏ k, f k t) * g i t j) y).det) =
    (c^n * (chosenRows g y).det) * ∏ k, (a k * ∏ i, f k (y i)) := by
  have h : (chosenRows (fun i t j => (∏ k, f k t) * g i t j) y).det =
      (∏ i, ∏ k, f k (y i)) * (chosenRows g y).det :=
    Matrix.det_mul_column (fun i => ∏ k, f k (y i)) (chosenRows g y)
  rw [h, prod_comm, prod_mul_distrib]
  ac_rfl

end GraphCounting.Wilf.LocalDivision
