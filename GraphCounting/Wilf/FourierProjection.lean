module

public import GraphCounting.Wilf.FourierFactors
public import GraphCounting.Wilf.InsertionStripProjection

/-! # From an entire row or column edge to a carry

Sum the z coefficients and take the first coordinate of the result.
The list computation works for every element of the coefficient ring.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Turing.MultiTapeTM ComputableInPolyTime LocalDivision Coordinates
open Polynomial

def residue (m : ℕ) (a : Word) := (baseCodec.sum m a).getD 0 0

theorem residue_time :
    ComputableInPolyTime (fun p => residue p.1 p.2) (encProd encUnary encWord) encNat :=
  listGetDWithInput (baseCodec.sum_poly (fst _ _) (snd _ _)) (const 0) 0

theorem base_sum (m : ℕ) (a : Value m) :
    baseCodec.sum m (enc m a) =
      baseCodec.encode m (Truncated.coefficients _ _ a) := by
  let R := truncation baseCodec degree_time
  let f := Truncated.coefficients (Scalar m) (D m)
  have eq : f a = ∑ i ∈ Finset.range (D m+1), entry (R.monic m) i a := by
    conv_lhs => rw [← reconstruct (R.monic m) (R.degree m).le a, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Algebra.smul_def, mul_comm]
    exact Truncated.coefficients_z_mul i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _
  change baseCodec.sum m (R.word m a) = baseCodec.encode m (f a)
  rw [eq]
  exact baseCodec.total_eq m _ _ _ (fun _ _ => rfl)

theorem residue_eq (m : ℕ) (a : Value m) :
    residue m (enc m a) =
      (project (N m).factorial (H m) (Truncated.coefficients _ _ a)).val := by
  rw [residue, base_sum]
  let R := cyclotomic factorial_time grid_time
  exact R.read (Truncated.coefficients _ _ a) (R.pos m) 0

end GraphCounting.Wilf.Fourier.Machine
