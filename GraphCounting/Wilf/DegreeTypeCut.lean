module

public import GraphCounting.Wilf.DegreeNetwork

/-! # The type join of Table 11.1

Once the cycles have been joined, each allowed degree contributes at most
k per label. The cutoff then keeps the entire cost polynomial. The ordinary
column recurrence applies to the selected series at the fixed row tuple.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision LocalDivision.Unrestricted Coloring
open GraphCounting.Wilf.Membership (M)
open scoped Classical

variable {n h : ℕ} [Fact h.Prime] (k : ℕ) (S : Finset ℕ) (hn : n < h)
    (y : Tuple n (ZMod h))

/-- At fixed y the full value of a cycle is known. Supply it as one
factor to the column recurrence, leaving the row kernel unchanged. -/
def typeFactors : Factors n (ZMod h) (Series n h) where
  normal := (Fourier.points hn).normal
  kernel := Fourier.kernel (Fourier.points hn)
  outside r := select (Fourier.points hn) S
    (series (Fourier.points hn) (Truncated.z _ _) y) r 1
  symbol _ _ := 1

theorem typeFactors_cycle (r : ℕ) :
    (typeFactors S hn y).cycle y r = select (Fourier.points hn) S
      (series (Fourier.points hn) (Truncated.z _ _) y) r 1 := by
  simp [Factors.cycle, typeFactors]

theorem typeFactors_kernel :
    (typeFactors S hn y).kernelDet y = kernelWeight (Fourier.points hn) y := rfl

variable (wide : degreeCap n < h) (hs : ∀ d ∈ S, d < n)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)

include wide hs bound

theorem afterCycles_eq (s : Shape n) :
    afterCycles hn S k s.val y = Truncated.coefficients _ _
      (kernelWeight (Fourier.points hn) y * cycleProduct ((typeFactors S hn y).cycle y) s.val) := by
  rw [afterCycles, ← type_rep s]
  simp only [cycleProduct, fullType, Multiset.map_map, Function.comp_def, typeFactors_cycle]
  exact congrArg (Truncated.coefficients _ _)
    (Cost.cutoff_product (Fourier.points hn) y Truncated.z_nil wide hn
      (factorial_zero n h) hs bound (rep s) (kernelWeight (Fourier.points hn) y))

theorem column_eq (s : Shape n) :
    column k S hn (s,y) = Truncated.coefficients _ _ ((typeFactors S hn y).cell (s,y)) := by
  rw [column, Factors.cell_separated, typeFactors_kernel]
  simp only [← nsmul_eq_mul, map_nsmul, afterCycles_eq k S hn y wide hs bound]

/-- The coefficient sum commutes with every prefix sum, including
infeasible multiplicity prefixes. -/
theorem columnWords_cut (pos : 0 < n) (u : List (Fin (n+1))) :
    (columnWords pos (ZMod h)).value (column k S hn) y u =
      Truncated.coefficients _ _
        ((columnWords pos (ZMod h)).value (typeFactors S hn y).cell y u) := by
  rw [Words.value, Words.value, grouped, grouped, map_sum]
  refine sum_congr rfl ?_
  rintro ⟨s,v⟩ hm
  have eq : v = y := (Prod.mk.inj (mem_filter.mp hm).2).1
  subst v
  exact column_eq k S hn y wide hs bound s

end GraphCounting.Wilf.Insertion.Strip.Table
