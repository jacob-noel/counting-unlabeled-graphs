module

public import GraphCounting.Wilf.CostJoin

/-! # The cost cutoff on a complete edge

Once all cycles have been joined, every term passes the cutoff. This
gives an equality with the ordinary filtered cycle product and lets us
apply the fixed-coloring identity in the original coefficient ring.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf

open GraphCounting.Wilf.Membership (partitions M)

/-- Lemma 10.1, equation (10.3). Every tuple uses one palette across
all lengths. The filter may select any degrees below the grid order,
in particular any subset of 0 through D. -/
theorem Coloring.selected_sum_zero {A : Type} [CommRing A] {n h D : ℕ} [Fact h.Prime]
    (g : Fourier.Grid h A) (y : LocalDivision.Unrestricted.Tuple n (ZMod h))
    {S : Finset ℕ} {z : A} (hz : z^(D+1) = 0) (wide : D < h)
    (char : (n.factorial : A) = 0) (hs : ∀ s ∈ S, s < h) :
    ∑ s ∈ partitions n, (M n s : A) *
      Coloring.cycleProduct (fun r => Coloring.select g S (Coloring.series g z y) r 1) s = 0 := by
  have pal := Coloring.series_palette g hz (Nat.factorial_pos n) char y
  obtain ⟨κ, _, w, eq⟩ := pal.restrict g hz wide hs
  refine Eq.trans ?_ (Coloring.sum_zero w char)
  refine Finset.sum_congr rfl fun s mem => congrArg (_ * ·) ?_
  unfold Coloring.cycleProduct
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro r hr
  simpa only [Coloring.select, mul_one] using eq r ((Membership.mem_partitions.mp mem).2 r hr)

end GraphCounting.Wilf

namespace GraphCounting.Wilf.Insertion.Cost

open Finset LaurentPolynomial Coloring LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (partitions mem_partitions M)

variable {A : Type} [CommRing A] {n h D k : ℕ} [Fact h.Prime]

def costSum (limit : ℕ) : LaurentPolynomial A →+ A where
  toFun P := ∑ i ∈ range (limit+1), P.coeff (i : ℤ)
  map_zero' := by simp
  map_add' := by simp [sum_add_distrib]

theorem cutoff_term (limit j : ℕ) (a : A) :
    costSum limit (C a * T (j : ℤ)) = if j ≤ limit then a else 0 := by
  rw [← single_eq_C_mul_T]
  change (∑ i ∈ range (limit+1), (AddMonoidAlgebra.single (j : ℤ) a).coeff (i : ℤ)) = _
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Nat.cast_inj]
  simp

private theorem product_terms {ι : Type} [Fintype ι] (a : ι → A) (j : ι → ℕ) :
    ∏ i, C (a i) * T (j i : ℤ) = C (∏ i, a i) * T (↑(∑ i, j i)) := by
  rw [prod_mul_distrib, map_prod, Nat.cast_sum]
  congr 1
  generalize (univ : Finset ι) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [prod_cons, sum_cons, T_add, ih]

variable (g : Fourier.Grid h A) (y : Tuple n (ZMod h))
    {S : Finset ℕ} {z : A}

/-- The support bound follows from the sum of the cycle lengths. -/
theorem cutoff_product (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (char : (n.factorial : A) = 0) (hs : ∀ s ∈ S, s < n)
    (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) (σ : Equiv.Perm (Fin n)) (a : A) :
    costSum (n*k) (C a * ∏ c : Cycles σ, joined g y S z (cycleLen c)) =
      a * ∏ c : Cycles σ, select g S (series g z y) (cycleLen c) 1 := by
  classical
  have step (c : Cycles σ) := join_cycle g y hz wide hn (Nat.factorial_pos n) char hs
    (cycleLen_pos c)
  simp_rw [step, ← sum_weight]
  rw [prod_univ_sum (fun _ => S), prod_univ_sum (fun _ => S), mul_sum, map_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have le : (∑ c, cycleLen c * min (d c) (n-1-d c)) ≤ n*k := by
    have mem := Fintype.mem_piFinset.mp hd
    calc
      _ ≤ ∑ c, cycleLen c * k := sum_le_sum fun c _ => Nat.mul_le_mul_left _ (bound _ (mem c))
      _ = n*k := by rw [← sum_mul, sum_cycleLen]
  rw [product_terms, ← mul_assoc, ← map_mul, cutoff_term, ite_eq_left le]

/-- At a fixed row tuple the last join is zero in the coefficient ring. -/
theorem columns_zero (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (char : (n.factorial : A) = 0) (hs : ∀ s ∈ S, s < n)
    (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) (a : A) :
    ∑ s ∈ partitions n, (M n s : A) *
      costSum (n*k) (C a * cycleProduct (joined g y S z) s) = 0 := by
  let H := fun r => select g S (series g z y) r 1
  have term (s) (mem : s ∈ partitions n) :
      costSum (n*k) (C a * cycleProduct (joined g y S z) s) =
        a * cycleProduct H s := by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp mem
    simp only [cycleProduct, fullType, Multiset.map_map, Function.comp_def]
    exact cutoff_product g y hz wide hn char hs bound σ a
  calc
    _ = a * ∑ s ∈ partitions n, (M n s : A) * cycleProduct H s := by
      rw [mul_sum]
      exact sum_congr rfl fun s h => by rw [term s h, mul_left_comm]
    _ = 0 := by
      rw [show (∑ s ∈ partitions n, (M n s : A) * cycleProduct H s) = 0 from
        selected_sum_zero g y hz wide char (fun s h => lt_trans (hs s h) hn), mul_zero]

end GraphCounting.Wilf.Insertion.Cost
