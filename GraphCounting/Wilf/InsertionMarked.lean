module

public import GraphCounting.Wilf.InsertionGraphs
public import GraphCounting.Wilf.ColorPalette

/-! # The marked fixed-graph enumerator at the row grid

For every assignment of degree markers, the determinant gives the sum
over one grid choice per row. At a complete tuple the graph permutation
enters only through the separate factors of its cycles, as in (10.1).
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Finset LocalDivision LocalDivision.Unrestricted
variable {A : Type} [CommRing A] {n h d : ℕ} [Fact h.Prime]
    {σ : Equiv.Perm (Fin n)} (g : Fourier.Grid h A) {z : A}

/-- The numerator and the two geometric factors in each evaluated row. -/
def markedRows (z : A) (x : Cycles σ → A) (i : Fin (n+1)) (t : ZMod h) (j : Fin (n+1)) :=
  (∏ c, Fourier.rowFactor g (cycleLen c) (Fourier.mark z x c) t) * Fourier.kernel g i t j

theorem marked_mean (hz : z^(d+1) = 0) (wide : d + 2*n < h) (x : Cycles σ → A) :
    symbolMatrix (marks z x) = meanRows g.normal (markedRows g z x) := by
  ext i j
  exact Fourier.symbol_mean g hz wide x i j

theorem outside_product (hz : z^(d+1) = 0) (x : Cycles σ → A) :
    Ring.inverse (outside (marks z x)) = ∏ c, Ring.inverse (1 + (Fourier.mark z x c)^2) := by
  apply Fourier.inverse_product
  intro c
  apply IsNilpotent.isUnit_one_add
  change IsNilpotent ((Fourier.mark z x c)^2)
  exact ⟨d+1, by rw [← pow_mul, mul_comm, pow_mul, Fourier.mark_nil hz,
    zero_pow (by decide)]⟩

/-- The normalized kernel G(y), independent of all cycle lengths and markers. -/
def kernelWeight (y : Tuple n (ZMod h)) :=
  g.normal^(n+1) * (chosenRows (Fourier.kernel g) y).det

theorem marked_tuple (hz : z^(d+1) = 0) (x : Cycles σ → A) (y : Tuple n (ZMod h)) :
    Ring.inverse (outside (marks z x)) *
      (g.normal^(n+1) * (chosenRows (markedRows g z x) y).det) =
      kernelWeight g y * ∏ c, Coloring.series g z y (cycleLen c) (x c) := by
  rw [outside_product hz]
  exact separate_cycles g.normal (fun c => Ring.inverse (1 + (Fourier.mark z x c)^2))
    (Fourier.kernel g) (fun c => Fourier.rowFactor g (cycleLen c) (Fourier.mark z x c)) y

/-- The value on a prefix in §9.3, including singular and zero branches. -/
theorem marked_prefix (hz : z^(d+1) = 0) (x : Cycles σ → A) (w : List (ZMod h))
    (hw : w.length ≤ n+1) :
    Ring.inverse (outside (marks z x)) *
      (g.normal^w.length * (partialRows g.normal (markedRows g z x) w).det) =
      ∑ y : Tuple n (ZMod h) with (List.ofFn y).take w.length = w,
        kernelWeight g y * ∏ c, Coloring.series g z y (cycleLen c) (x c) := by
  rw [det_partialRows _ _ _ hw, mul_sum]
  exact sum_congr rfl fun y _ => marked_tuple g hz x y

/-- Equation (10.1) with all degree markers free, for every permutation. -/
theorem marked_sum [Fintype {G : SimpleGraph (Fin n) // Fixes σ G}]
    (hz : z^(d+1) = 0) (wide : d + 2*n < h) (x : Cycles σ → A) :
    (∑ G : {G : SimpleGraph (Fin n) // Fixes σ G},
      z^(2 * Nat.card G.val.edgeSet) * ∏ c, x c ^ cycleDegree G.val c) =
      ∑ y : Tuple n (ZMod h),
        kernelWeight g y * ∏ c, Coloring.series g z y (cycleLen c) (x c) := by
  rw [fixed_graph_determinant (show IsNilpotent z from ⟨d+1,hz⟩), marked_mean g hz wide,
    det_meanRows, mul_comm, mul_sum]
  exact sum_congr rfl fun y _ => marked_tuple g hz x y

end GraphCounting.Wilf.Insertion
