import BoundedTime
import GraphCounting.Wilf.DegreeSignedReader
import GraphCounting.Wilf.DegreeCorollaries

/-! # Counting graphs with prescribed allowed degrees

Both verifiers take the same indicator vector. Below the fixed cutoff
the witness is a canonical adjacency matrix. Above it the reservation
and the five stages of Table 11.1 determine the verifier.
-/

namespace GraphCounting.Wilf

open Cslib.Complexity Turing.MultiTapeTM
open Degrees.Reserve.Machine

/-- Theorem 1.3. The order is exactly the length of the input mask. -/
theorem allowed_degrees : R ∈ SharpP encBits :=
  Degrees.Bounded.allowed_of_descriptions (D := CopyCode.reader)
    CopyCode.uniform CopyCode.describes

/-- Corollary 1.4, including the unary pairing in §1.2. -/
theorem degree_counts :
    regular ∈ SharpP (encProd encUnary encUnary) ∧
    maximumDegree ∈ SharpP (encProd encUnary encUnary) ∧
    regular ∘ UnaryPair.unpack ∈ SharpP₁ ∧ maximumDegree ∘ UnaryPair.unpack ∈ SharpP₁ :=
  degree_counts_of_allowed allowed_degrees

/-- Corollary 1.5. The additive identity gives the subtraction formula
`noIsolates_eq` by cancellation at every positive order. -/
theorem first_difference :
    noIsolates 0 = 1 ∧ (∀ n, u (n+1) = noIsolates (n+1) + u n) ∧ UnaryComplete noIsolates :=
  first_difference_of_allowed allowed_degrees

#print axioms allowed_degrees
#print axioms degree_counts
#print axioms first_difference

end GraphCounting.Wilf
