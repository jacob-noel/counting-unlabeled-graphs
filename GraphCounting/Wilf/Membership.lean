module

public import GraphCounting.Wilf.FiniteGraphs
public import GraphCounting.Wilf.FourierProjection
public import GraphCounting.Wilf.LocalDivisionUniform
public import GraphCounting.Wilf.Theorem

/-! # The unrestricted graph verifier

At large orders the witness consists of a floor position and one
acceptance bit. At a reserved position the packed description names a
copy of a local carry. For the finite initial segment we use the least
adjacency matrix in each isomorphism class.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf

namespace Fourier.Machine

open Cslib.Complexity LocalDivision.Unrestricted

def graphReader := reader codec data residue H

theorem uniform : graphReader.Uniform Turing.MultiTapeTM.encUnary :=
  reader_uniform codec efficient residue_time grid_time

theorem count (m : ℕ) (hm : 2^16 ≤ m) :
    acceptCount graphReader.verify m (Floor.bits m+1) = u m := by
  have eq : N m = m := actual (by omega)
  exact reader_count eq (eq.symm ▸ hm) (grid_spec m).2.2.le (realizes m)
    (project (N m).factorial (H m)) (Truncated.coefficients _ _) (residue_eq m)
    (factorial_zero _ _) (palette (large m)) (project_one _ _) (entrance (large m) (wide m))

end Fourier.Machine

open Fourier.Machine Turing.MultiTapeTM.ComputableInPolyTime

/-- Membership in Theorem 1.1 with the actual quotient and binary witnesses. -/
theorem u_mem : u ∈ SharpP₁ :=
  FiniteGraphs.membership (unary_add' uniform.width (const 1)) uniform.verify_poly count

/-- The oracle receives only unary graph orders. -/
theorem u_complete : UnaryComplete u :=
  ⟨u_mem, graph_hard⟩

end GraphCounting.Wilf
