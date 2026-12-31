module

public import DegreeSpecification

/-! # The statements to be checked

Each `sorry` marks a proof requested by the comparator. The solution
is built separately and imports only the definitions from this side.
-/

public section

namespace UnlabelledGraphs

-- Theorem 1.1
theorem membership : u ∈ SharpP₁ := by sorry

theorem hardness : ∀ f ∈ SharpP₁, Reduces f u := by sorry

theorem completeness : u ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f u := by sorry

-- Corollary 1.2
theorem wilf : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ := by sorry

theorem conjecture : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ := by sorry

open Cslib.Complexity Turing.MultiTapeTM

-- Theorem 1.3. One verifier and witness polynomial for all masks.
theorem allowed_degrees : R ∈ SharpP encBits := by sorry

-- Corollary 1.4. Both encodings allow the degree to vary with the input.
theorem degree_counts :
    regular ∈ SharpP (encProd encUnary encUnary) ∧
    maximumDegree ∈ SharpP (encProd encUnary encUnary) ∧
    ∃ r m : ℕ → ℕ, r ∈ SharpP₁ ∧ m ∈ SharpP₁ ∧
      ∀ n k, r (pair n k) = regular (n,k) ∧ m (pair n k) = maximumDegree (n,k) := by sorry

-- Corollary 1.5. Addition expresses the first difference exactly in ℕ.
theorem first_difference :
    noIsolates 0 = 1 ∧ (∀ n, u (n+1) = noIsolates (n+1) + u n) ∧
    noIsolates ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f noIsolates := by sorry

end UnlabelledGraphs
