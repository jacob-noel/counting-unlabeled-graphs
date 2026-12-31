module

public import GraphCounting.Wilf.DegreeDoubleGrid
public import GraphCounting.Wilf.DegreeNetwork

/-! # The determinant split in Table 11.1

Each word fixes an initial segment of row choices. The remaining rows
are averaged inside the determinant before either coefficient sum.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (M)
open scoped Classical

variable {n h : ℕ} (b : Sides n) (x : GridAt h b)

theorem determinantTree_valid_iff (u : List (ZMod h)) :
    (determinantTree n h).valid ⟨b,x⟩ u ↔ u.length ≤ n := by
  rw [Words.valid]
  refine ⟨And.left,fun hu => ⟨hu,Or.inr ?_⟩⟩
  let y : Tuple n (ZMod h) := fun j => u.getD j.val 0
  refine ⟨(⟨b,x⟩,y),Prod.ext rfl ?_⟩
  change (List.ofFn y).take u.length = u
  refine List.ext_getElem (by simp [min_eq_left (show u.length ≤ n+1 by omega)]) ?_
  intro i _ hi
  simp only [List.getElem_take,List.getElem_ofFn,y,List.getD_eq_getElem _ _ hi]

variable [Fact h.Prime] (k : ℕ) (S : Finset ℕ) (hn : n < h)

theorem determinantTree_cut (wide : degreeCap n < h) (u : List (ZMod h)) (le : u.length ≤ n+1) :
    (determinantTree n h).value (row k S hn) ⟨b,x⟩ u =
      (M n b.1.val : Base n h) * Truncated.coefficients _ _
        (Cost.doubleMean (Fourier.points hn) (Cost.totalBase b.2) (n*k)
          (Cost.mixedValue (Fourier.points hn) (Truncated.z _ _) S b.2 x u)) := by
  rw [Cost.doubleMean_prefix _ Truncated.z_nil wide (Nat.factorial_pos n) (factorial_zero n h)
        S b.2 x u le, map_sum, mul_sum]
  simp only [Words.value, Words.tag, determinantTree, grouped, sum_filter,
    Fintype.sum_prod_type_right, Prod.mk.injEq, ite_and, Fintype.sum_ite_eq',
    row, edge]

end GraphCounting.Wilf.Insertion.Strip.Table
