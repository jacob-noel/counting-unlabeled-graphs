module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-! # Consecutive integer samples of a polynomial

For nodes N through N+k, clear the denominators of the Lagrange
basis with their product. The resulting polynomial has integer
coefficients. Its value at each node is the sample multiplied by
this same product. A single exact division at the target suffices.
-/

@[expose] public section

namespace GraphCounting.Wilf.LagrangeRows

open Finset Polynomial

def node (N i : ℕ) : ℤ := ↑(N+i)

def numerator (N k i : ℕ) (x : ℤ) : ℤ :=
  ∏ j ∈ (range (k+1)).erase i, (x - node N j)

def denominator (N k i : ℕ) := numerator N k i (node N i)

def common (N k : ℕ) := ∏ i ∈ range (k+1), denominator N k i

def multiplier (N k i : ℕ) :=
  ∏ j ∈ (range (k+1)).erase i, denominator N k j

def combine (N k : ℕ) (samples : ℕ → ℤ) (x : ℤ) :=
  ∑ i ∈ range (k+1), samples i * multiplier N k i * numerator N k i x

/-- We evaluate only at targets where the interpolated value is a natural number. -/
def read (N k c : ℕ) (samples : ℕ → ℤ) : ℕ :=
  (combine N k samples c).natAbs / (common N k).natAbs

private theorem injective (N : ℕ) : Function.Injective (node N) := by
  intro i j eq
  simpa [node] using eq

theorem nonzero (N k : ℕ) : common N k ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  unfold denominator numerator
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr fun eq => (mem_erase.mp hj).1 ((injective N eq).symm)

private theorem at_node (N k : ℕ) (samples : ℕ → ℤ) (i : ℕ) (hi : i ∈ range (k+1)) :
    combine N k samples (node N i) = common N k * samples i := by
  rw [combine, sum_eq_single_of_mem i hi]
  · rw [mul_assoc, show numerator N k i (node N i) = denominator N k i from rfl,
      multiplier, prod_erase_mul _ _ hi, common, mul_comm]
  · intro j _ ne
    have zero : numerator N k j (node N i) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne, hi⟩) (sub_self _)
    rw [zero,mul_zero]

private noncomputable def basis (N k i : ℕ) : ℤ[X] :=
  ∏ j ∈ (range (k+1)).erase i, (X - C (node N j))

private noncomputable def polynomial (N k : ℕ) (samples : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (k+1), C (samples i * multiplier N k i) * basis N k i

private theorem degree (N k : ℕ) (samples : ℕ → ℤ) :
    (polynomial N k samples).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  rw [basis, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const,card_erase_of_mem hi, card_range, smul_eq_mul,
    mul_one, Nat.add_sub_cancel, le_refl]

private theorem value (N k : ℕ) (samples : ℕ → ℤ) (x : ℤ) :
    (polynomial N k samples).eval x = combine N k samples x := by
  simp only [polynomial,basis,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,
    combine,numerator]

/-- Lagrange interpolation after clearing the common denominator. -/
theorem combine_eq {N k : ℕ} {samples : ℕ → ℤ} (P : ℤ[X]) (deg : P.natDegree ≤ k)
    (hs : ∀ i, i ≤ k → samples i = P.eval (node N i)) (x : ℤ) :
    combine N k samples x = common N k * P.eval x := by
  have agree : polynomial N k samples = C (common N k) * P := by
    have distinct : Function.Injective (fun i : Fin (k+1) => node N i.val) :=
      (injective N).comp Fin.val_injective
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ distinct
    · intro i
      rw [value, at_node _ _ _ _ (mem_range.mpr i.isLt), hs _ (Nat.le_of_lt_succ i.isLt),
        eval_mul, eval_C]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (degree _ _ _) ((natDegree_C_mul_le _ _).trans deg))
  rw [← value,agree,eval_mul,eval_C]

private noncomputable def falling (k : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
  ∑ j ∈ range (k+1), C (a j : ℤ) * descPochhammer ℤ j

private theorem falling_value (k : ℕ) (a : ℕ → ℕ) (x : ℕ) :
    (falling k a).eval (x : ℤ) = ↑(∑ j ∈ range (k+1), x.descFactorial j * a j) := by
  simp only [falling,eval_finsetSum,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.cast_sum,Nat.cast_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The scaled rows of both §2 and Appendix A are nonnegative linear
combinations of falling factorials. No separation at the target is needed. -/
theorem read_falling {N k : ℕ} (c : ℕ) (a : ℕ → ℕ) {samples : ℕ → ℤ}
    (hs : ∀ i, i ≤ k → samples i = ↑(∑ j ∈ range (k+1), (N+i).descFactorial j * a j)) :
    read N k c samples = ∑ j ∈ range (k+1), c.descFactorial j * a j := by
  have deg : (falling k a).natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [descPochhammer_natDegree]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  have fit (i) (hi : i ≤ k) : samples i = (falling k a).eval (node N i) :=
    (hs i hi).trans (falling_value k a (N+i)).symm
  rw [read, combine_eq _ deg fit, falling_value, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (nonzero N k)))]

end GraphCounting.Wilf.LagrangeRows
