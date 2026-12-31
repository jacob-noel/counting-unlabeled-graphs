module

public import GraphCounting.Complexity.Batch

/-! # Hardness of a table with two unary indices -/

@[expose] public section

namespace GraphCounting

open Cslib.Complexity Turing.MultiTapeTM

/-- Every unary counting problem reduces nonadaptively to entries of `F`.
Both query indices are written in unary and replies are binary. -/
def TableHard (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ f ∈ SharpP₁, Nonempty (Batch encUnary (encProd encUnary encUnary) f (Function.uncurry F))

end GraphCounting
