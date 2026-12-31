module

public import GraphCounting.Wilf.Verifier
public import GraphCounting.Wilf.Complexity

/-! # The counting upper bound in Wilf's question

The graph sequence is defined using the quotient by isomorphism in
`Graphs`. The polynomial-time computation below counts graph–automorphism
pairs and divides by the (binary) factorial.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Turing.MultiTapeTM

theorem graphBatch :
    ∃ r : Batch encUnary encUnary u (fun n => n.factorial * u n),
      r.queries = fun n => [n] :=
  factorialBatch factorial_mul_u_mem

/-- If all unary counting functions are in FP, so is the ordinary number
of unlabelled simple graphs. -/
theorem u_mem_FP₁ (h : SharpP₁ ⊆ FP₁) : u ∈ FP₁ :=
  mem_FP₁_of_factorial_mul factorial_mul_u_mem h

theorem separation_of_no_algorithm (h : u ∉ FP₁) : ¬ SharpP₁ ⊆ FP₁ :=
  mt u_mem_FP₁ h

end GraphCounting.Wilf
