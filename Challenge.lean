module

public import Specification

/-! # The statements to be checked

Each `sorry` marks a proof requested by the comparator. The solution
is built separately and imports only the definitions from this side.
-/

public section

namespace UnlabelledGraphs

-- Theorem 1
theorem membership : u ∈ SharpP₁ := by sorry

theorem hardness : ∀ f ∈ SharpP₁, Reduces f u := by sorry

theorem completeness : u ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f u := by sorry

-- Corollary 2
theorem wilf : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ := by sorry

theorem conjecture : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ := by sorry

end UnlabelledGraphs
