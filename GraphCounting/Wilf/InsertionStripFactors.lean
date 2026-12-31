module

public import GraphCounting.Wilf.InsertionStripSingles
public import GraphCounting.Wilf.InsertionStripAnalytic

/-! # Factors of the pattern polynomial in Lemma 11.1

Write t for the variable of the full-cost polynomial. Substituting
t² for the half-cost variable avoids fractional powers. The evaluation
bound will use t equal to the square root of the argument in the paper.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {A : Type} [CommRing A]

def blank (side : Cycles σ → Bool) (a : ℕ) : Prefix side a :=
  ⟨fun _ => .free, fun _ => none⟩

theorem blank_accepts (P : Pattern side a) : (blank side a).accepts P :=
  ⟨fun _ => trivial, fun _ _ h => by cases h⟩

def outFactor (side : Cycles σ → Bool) (t : A) (o : PairOrbit σ) :=
  t ^ orbitCost side o False + t ^ orbitCost side o True

theorem outFactor_pair (side : Cycles σ → Bool) (t : A) {v w : Fin n} (ne : v ≠ w) :
    outFactor side t (pairClass σ v w ne) =
      if side (classOf σ v) = side (classOf σ w) then
        1 + t^(2 * size (pairClass σ v w ne))
      else 2 * t^size (pairClass σ v w ne) := by
  rw [outFactor, orbitCost_pair, orbitCost_pair]
  cases side (classOf σ v) <;> cases side (classOf σ w) <;>
    simp [endCost, mul_comm, add_comm, two_mul]

def colFactor (v : AllColumns side a) (t : A) :=
  if v.1.1 = side (col v.1 v.2) then Z a (t^2) else Z a (1 : A) * t^a

theorem cell_cost (v : AllColumns side a) (i : Fin a) (e : Prop) :
    orbitCost side (cellOrbit (v,i)) e =
      endCost e v.1.1 + endCost e (side (col v.1 v.2)) := by
  have form := orbitCost_pair side (cells_ne v.1 v.2 i) e
  rw [show size (pairClass σ _ _ (cells_ne v.1 v.2 i)) = 1 from cell_size v i, one_mul] at form
  rw [cellOrbit, form, show side (classOf σ (vertex v.1 i)) = v.1.1 from (on_side _ _).2]
  rfl

private theorem binary_cell (v : AllColumns side a) (i : Fin a) (t : A) :
    factor (fun _ => True) (fun e => t ^ orbitCost side (cellOrbit (v,i)) e) =
      if v.1.1 = side (col v.1 v.2) then 1 + t^2 else 2*t := by
  simp only [factor, cell_cost, endCost]
  cases v.1.1 <;> cases side (col v.1 v.2) <;> simp [two_mul, add_comm]

private theorem single_cell (v : AllColumns side a) (i j : Fin a) (t : A) :
    t ^ orbitCost side (cellOrbit (v,j)) (single v.1.1 i j) =
      if v.1.1 = side (col v.1 v.2) then (if j = i then t^2 else 1) else t := by
  rw [cell_cost]
  cases v.1.1 <;> cases side (col v.1 v.2) <;> by_cases h : j = i <;>
    simp [endCost,single,h]

theorem count_column_free (v : AllColumns side a) (j : Fin a) (t : A) :
    countColumn j v.1.1 .free (fun i e => t ^ orbitCost side (cellOrbit (v,i)) e) =
      colFactor v t := by
  simp only [countColumn, columnValue, binary_cell, single_cell, ColumnPrefix.accepts,
    ite_true, filter_ne']
  by_cases h : v.1.1 = side (col v.1 v.2)
  · simp only [colFactor, h, ite_true, prod_ite_eq', mem_univ, prod_const, sum_const, card_univ,
      Fintype.card_fin, card_erase_of_mem, nsmul_eq_mul]
    rfl
  · simp only [colFactor, h, ite_false, prod_const, sum_const, card_univ, Fintype.card_fin,
      card_erase_of_mem (mem_univ _), nsmul_eq_mul, Z, mul_pow, one_add_one_eq_two, mul_one,
      sub_mul]

/-- The four cases in the factor table of §11.4. -/
theorem pattern_product (side : Cycles σ → Bool) (j : Fin a) (t : A) :
    (∑ P : Pattern side a, t ^ patternCost P) =
      (∏ v : AllColumns side a, colFactor v t) *
      (∏ o : Outside side a, outFactor side t o.val) := by
  have eq := (blank side a).countProduct_eq j t
  rw [filter_true_of_mem (fun P _ => blank_accepts P)] at eq
  rw [← eq, Prefix.countProduct]
  dsimp only
  congr 1
  · exact prod_congr rfl fun v _ => count_column_free v j t
  · refine prod_congr (by ext; simp) fun o _ => ?_
    simp [blank, permits, factor, outFactor, orbitCost]

end GraphCounting.Wilf.Insertion.Strip
