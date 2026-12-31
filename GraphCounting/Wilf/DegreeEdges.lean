module

public import GraphCounting.Wilf.InsertionStripProjection

/-! # Complete determinant edges in Table 11.1

After the patterns are joined each cycle still carries both a side and
a grid point. At a complete tuple all factors separate over cycles.
The cost and edge-end coefficient sums are delayed until the entire
product is formed.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset LaurentPolynomial Fourier Coloring LocalDivision LocalDivision.Unrestricted Cost
open scoped Classical

variable {A B : Type} [CommRing A] [CommRing B] {n D h : ℕ} [Fact h.Prime]
  {σ : Equiv.Perm (Fin n)}

theorem kernel_map (f : A →+* B) (g : Grid h A) (y : Tuple n (ZMod h)) :
    kernelWeight (g.map f) y = f (kernelWeight g y) := by
  rw [kernelWeight, kernelWeight, map_mul, map_pow, RingHom.map_det]
  congr 2
  ext i j
  change Fourier.kernel (g.map f) i (y i) j = f (Fourier.kernel g i (y i) j)
  simp only [Fourier.kernel, Fourier.basis]
  split <;> simp only [map_one, map_add, map_mul, Grid.evaluate_T, Grid.map]

theorem filter_map (f : A →+* B) (g : Grid h A) (S : Finset ℕ)
    (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :
    filterWeight (g.map f) S side x = f (filterWeight g S side x) := by
  simp only [filterWeight, Grid.test, Grid.map, map_prod, map_mul, map_sum]

def cycleEdge (g : Grid h A) (z : A) (y : Tuple n (ZMod h)) (S : Finset ℕ)
    (r : ℕ) (b : Bool) (x : ZMod h) : LaurentPolynomial A :=
  T (base n r b : ℤ) *
    series (g.map C) (C z) y r (C (g.point x) * T (twist r b)) *
    C (g.normal * g.test (sideSet n S b) x)

def rowEdge (g : Grid h A) (z : A) (S : Finset ℕ)
    (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) (y : Tuple n (ZMod h)) :=
  C (kernelWeight g y) * ∏ c, cycleEdge g z y S (cycleLen c) (side c) (x c)

theorem split_edge (g : Grid h A) {z : A} (hz : z^(D+1) = 0) (wide : D + 2*n < h)
    (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :
    phi (C z) side (fun c => C (g.point (x c))) * C (filterWeight g S side x) =
      ∑ y, rowEdge g z S side x y := by
  have nil : (C z : LaurentPolynomial A) ^ (D+1) = 0 := by rw [← map_pow, hz, map_zero]
  rw [split_rows (g.map C) nil wide, sum_mul]
  exact sum_congr rfl fun y _ => by
    rw [kernel_map]
    simp only [rowEdge, cycleEdge, Cost.shifted, filterWeight, map_mul, map_prod, prod_mul_distrib, mul_assoc]

theorem join_one (g : Grid h A) (z : A) (S : Finset ℕ) (y : Tuple n (ZMod h)) (r : ℕ) :
    ∑ b, ∑ x, cycleEdge g z y S r b x = joined g y S z r := by
  rw [joined]
  refine sum_congr rfl fun b _ => ?_
  rw [select, Grid.mean, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by
    simp only [cycleEdge, Grid.map, Grid.test, map_sum, map_mul]
    ac_rfl

/-- All choices of a grid point and a side for each cycle, summed
without mixing choices from distinct cycles. -/
theorem join_edge (g : Grid h A) (z : A) (S : Finset ℕ) (y : Tuple n (ZMod h))
    (σ : Equiv.Perm (Fin n)) :
    ∑ side : Cycles σ → Bool, ∑ x, rowEdge g z S side x y =
      C (kernelWeight g y) * cycleProduct (joined g y S z) (fullType σ) := by
  simp only [rowEdge, ← mul_sum, cycleProduct, fullType, Multiset.map_map, Function.comp_def]
  change _ = C (kernelWeight g y) * ∏ c : Cycles σ, joined g y S z (cycleLen c)
  simp_rw [← join_one]
  rw [Fintype.prod_sum (κ := fun _ : Cycles σ => Bool)]
  congr 1
  exact sum_congr rfl fun side _ =>
    (Fintype.prod_sum (κ := fun _ : Cycles σ => ZMod h)
      (fun c j => cycleEdge g z y S (cycleLen c) (side c) j)).symm

variable (hn : n < h) (S : Finset ℕ) (k : ℕ)

def edge (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) (y : Tuple n (ZMod h)) :
    Base n h :=
  Truncated.coefficients _ _ (costSum (n*k)
    (rowEdge (Fourier.points hn) (Truncated.z _ _) S side x y))

theorem edge_sum (wide : degreeCap n + 2*n < h)
    (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :
    emptyValue hn k side S x = ∑ y, edge hn S k side x y := by
  have eq := split_edge (Fourier.points hn) Truncated.z_nil wide S side x
  unfold emptyValue
  rw [← filter_map (AdjoinRoot.of _) (factorialGrid hn)]
  change Truncated.coefficients _ _ (costSum _ (_ * C (filterWeight (Fourier.points hn) S side x))) = _
  rw [eq, map_sum, map_sum]
  rfl

def afterCycles (s : Multiset ℕ) (y : Tuple n (ZMod h)) : Base n h :=
  Truncated.coefficients _ _ (costSum (n*k) (C (kernelWeight (Fourier.points hn) y) *
    cycleProduct (joined (Fourier.points hn) y S (Truncated.z _ _)) s))

theorem cycle_sum (σ : Equiv.Perm (Fin n)) (y : Tuple n (ZMod h)) :
    ∑ side : Cycles σ → Bool, ∑ x, edge hn S k side x y =
      afterCycles hn S k (fullType σ) y := by
  rw [afterCycles, ← join_edge]
  simp only [edge, map_sum]

open GraphCounting.Wilf.Membership (partitions M)

theorem type_sum (wide : degreeCap n + 2*n < h)
    (hs : ∀ s ∈ S, s < n) (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) (y : Tuple n (ZMod h)) :
    ∑ s ∈ partitions n, (M n s : Base n h) * afterCycles hn S k s y = 0 := by
  have e := columns_zero (Fourier.points hn) y Truncated.z_nil
    (show degreeCap n < h by omega) hn (factorial_zero _ _) hs bound (kernelWeight (Fourier.points hn) y)
  have e' := congrArg (Truncated.coefficients (Base n h) (degreeCap n)) e
  simpa only [afterCycles, ← nsmul_eq_mul, map_sum, map_nsmul, map_zero] using e'

end GraphCounting.Wilf.Insertion.Strip
