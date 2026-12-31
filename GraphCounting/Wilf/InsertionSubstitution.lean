module

public import GraphCounting.Wilf.InsertionCost

/-! # The cost variable in the determinant

The graph polynomial has no negative cost exponents. Its determinant
computation takes place over Laurent polynomials so that the twist for a
high vertex is allowed to have negative exponent.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Cost

open Finset LaurentPolynomial LocalDivision LocalDivision.Unrestricted
variable {A : Type} [CommRing A] {n h D : ℕ} {σ : Equiv.Perm (Fin n)}

/-- The fixed part η of the cost and the exponent on the degree marker. -/
def base (n r : ℕ) (b : Bool) := if b then r*(n-1) else 0
def twist (r : ℕ) (b : Bool) : ℤ := if b then -(r : ℤ) else r

theorem charge_weight {s : ℕ} (hs : s < n) (b : Bool) (r : ℕ) :
    T (base n r b : ℤ) * T (twist r b) ^ s =
      (T (↑(r * charge n b s)) : LaurentPolynomial A) := by
  rw [T_pow, ← T_add]
  congr 1
  cases b
  · simp [base, twist, charge, mul_comm]
  · simp only [base, twist, charge, ite_true, Nat.cast_mul,
      Nat.cast_sub (show s ≤ n-1 by omega)]
    ring

/-- The prefactor exponent in (11.3). -/
def totalBase (side : Cycles σ → Bool) := ∑ c, base n (cycleLen c) (side c)

def shifted (side : Cycles σ → Bool) (x : Cycles σ → LaurentPolynomial A) (c : Cycles σ) :=
  x c * T (twist (cycleLen c) (side c))

theorem totalBase_le (side : Cycles σ → Bool) : totalBase side ≤ n*(n-1) := by
  unfold totalBase
  conv => rhs; lhs; rw [← sum_cycleLen σ]
  rw [sum_mul]
  exact sum_le_sum fun c _ => by cases side c <;> simp [base]

theorem power_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (T (↑(∑ i ∈ s, f i) : ℤ) : LaurentPolynomial A) = ∏ i ∈ s, T (f i : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih => rw [sum_insert hc, prod_insert hc, Nat.cast_add, T_add, ih]

theorem base_product (side : Cycles σ → Bool) :
    (T (totalBase side : ℤ) : LaurentPolynomial A) =
      ∏ c, T (base n (cycleLen c) (side c) : ℤ) :=
  power_sum univ (fun c => base n (cycleLen c) (side c))

theorem graph_weight {G : SimpleGraph (Fin n)} (fixed : Fixes σ G)
    (side : Cycles σ → Bool) (x : Cycles σ → LaurentPolynomial A) :
    T (total G (side ∘ classOf σ) : ℤ) * ∏ c, x c ^ cycleDegree G c =
      T (totalBase side : ℤ) * ∏ c, shifted side x c ^ cycleDegree G c := by
  rw [by_cycle fixed, base_product, ← prod_mul_distrib]
  rw [power_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [shifted, mul_pow, ← charge_weight (degree_lt G c), mul_assoc, mul_comm _ (x c ^ _)]

variable [Fintype {G : SimpleGraph (Fin n) // Fixes σ G}]

/-- The empty pattern prefix includes every fixed graph, without a degree or cost test. -/
def phi (z : LaurentPolynomial A) (side : Cycles σ → Bool)
    (x : Cycles σ → LaurentPolynomial A) :=
  ∑ G : {G : SimpleGraph (Fin n) // Fixes σ G},
    z^(2 * Nat.card G.val.edgeSet) * (T (total G.val (side ∘ classOf σ) : ℤ) *
      ∏ c, x c ^ cycleDegree G.val c)

/-- Equation (11.3), prior to splitting the rows. -/
theorem substitution (z : LaurentPolynomial A) (side : Cycles σ → Bool)
    (x : Cycles σ → LaurentPolynomial A) :
    phi z side x = T (totalBase side : ℤ) *
      ∑ G : {G : SimpleGraph (Fin n) // Fixes σ G},
        z^(2 * Nat.card G.val.edgeSet) * ∏ c, shifted side x c ^ cycleDegree G.val c := by
  rw [phi, mul_sum]
  refine sum_congr rfl fun G _ => ?_
  rw [graph_weight G.property, mul_left_comm]

theorem determinant {z : LaurentPolynomial A} (hz : IsNilpotent z)
    (side : Cycles σ → Bool) (x : Cycles σ → LaurentPolynomial A) :
    phi z side x = T (totalBase side : ℤ) *
      ((symbolMatrix (marks z (shifted side x))).det *
        Ring.inverse (outside (marks z (shifted side x)))) := by
  rw [substitution, fixed_graph_determinant hz]

/-- Distribute the prefactor among the cycle factors at a complete row tuple. -/
theorem split_rows [Fact h.Prime] (g : Fourier.Grid h (LaurentPolynomial A))
    {z : LaurentPolynomial A} (hz : z^(D+1) = 0) (wide : D + 2*n < h)
    (side : Cycles σ → Bool) (x : Cycles σ → LaurentPolynomial A) :
    phi z side x =
      ∑ y : Tuple n (ZMod h), kernelWeight g y *
        ∏ c, T (base n (cycleLen c) (side c) : ℤ) *
          Coloring.series g z y (cycleLen c) (shifted side x c) := by
  rw [substitution, marked_sum g hz wide, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [base_product, prod_mul_distrib, mul_left_comm]

end GraphCounting.Wilf.Insertion.Cost
