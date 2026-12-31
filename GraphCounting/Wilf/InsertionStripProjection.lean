module

public import GraphCounting.Wilf.InsertionStripGrid
public import GraphCounting.Wilf.FourierNetwork

/-! # The empty pattern prefix over the concrete grid

At the input the table contains integers. After the grid split and
pattern join the edge carries a determinant with two formal variables.
The two coefficient sums return to the same base ring.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf

namespace Fourier.Truncated

open Polynomial
variable {D : ℕ} {B : Type} [CommRing B]

theorem coefficients_z_mul (j : ℕ) (hj : j ≤ D) (q : B) :
    coefficients B D ((z B D)^j * AdjoinRoot.of _ q) = q := by
  let f := AdjoinRoot.modByMonicHom (monic_X_pow (R := B) (D+1))
  have he : eval 1 (f (z B D ^ j)) = 1 := coefficients_z j hj
  rw [mul_comm, show AdjoinRoot.of _ q * z B D ^ j = q • (z B D ^ j) from
    (Algebra.smul_def q (z B D ^ j)).symm]
  change eval 1 (f (q • (z B D ^ j))) = _
  rw [map_smul, smul_eq_C_mul, eval_mul, eval_C, he, mul_one]

end Fourier.Truncated

namespace Insertion.Strip

open Fourier Finset Cost LaurentPolynomial
open GraphCounting.Wilf.Membership (M)

variable {n h : ℕ} [Fact h.Prime] {σ : Equiv.Perm (Fin n)}
    {S : Finset ℕ}

/-- Complete edge at the empty pattern prefix, before including the
class size. -/
def emptyValue (hn : n < h) (k : ℕ) (side : Cycles σ → Bool) (S : Finset ℕ)
    (x : Cycles σ → ZMod h) : Base n h :=
  Truncated.coefficients _ _ (costSum (n*k)
    (phi (C (Truncated.z _ (degreeCap n))) side (fun c => C ((Fourier.points hn).point (x c))) *
      C (AdjoinRoot.of _ (filterWeight (factorialGrid hn) S side x))))

theorem empty_eq (hn : n < h) (a k : ℕ) (side : Cycles σ → Bool) (S : Finset ℕ)
    (x : Cycles σ → ZMod h) :
    emptyValue hn k side S x =
      ∑ P : Pattern side a with patternCost P ≤ n*k,
        evaluate P (gateAt (factorialGrid hn) S side x) :=
  join_empty (factorialGrid hn) (AdjoinRoot.of _) (Truncated.z _ (degreeCap n))
    (Truncated.coefficients _ _) Truncated.coefficients_z_mul a k side S x

/-- The two stages of Table 11.1 up to the empty prefix, with the type
multiplicity restored. -/
theorem input_to_empty (hn : n < h) (hs : ∀ s ∈ S, s < n) (a k : ℕ) (side : Cycles σ → Bool) :
    ((∑ P : Pattern side a with patternCost P ≤ n*k, input S P : ℕ) : Base n h) =
      ∑ x, (M n (fullType σ) : Base n h) * emptyValue hn k side S x := by
  rw [Nat.cast_sum]
  simp_rw [split_input (factorialGrid hn) hn hs]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [empty_eq hn a, mul_sum]

end Insertion.Strip

end GraphCounting.Wilf
