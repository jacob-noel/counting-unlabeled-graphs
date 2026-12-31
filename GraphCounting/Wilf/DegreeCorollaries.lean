module

public import GraphCounting.Wilf.DegreeQueries
public import GraphCounting.Wilf.Theorem

/-! # Consequences of the allowed-degree verifier

The hardness direction of Corollary 1.5 is independent of Theorem 1.3.
The two membership deductions take exactly its indicator-vector statement.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Cslib.Complexity Turing.MultiTapeTM

theorem u_zero : u 0 = 1 := by
  have up : u 0 ≤ 1 := by simpa using u_le 0
  have low : 0 < u 0 := by
    let : Nonempty (Quotient (graphIso 0)) := ⟨Quotient.mk _ ⊥⟩
    exact Nat.card_pos
  omega

theorem noIsolates_hard : ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f noIsolates) :=
  noIsolates_hard_of_batches graph_hard

theorem degree_counts_of_allowed (allowed : R ∈ SharpP encBits) :
    regular ∈ SharpP (encProd encUnary encUnary) ∧
    maximumDegree ∈ SharpP (encProd encUnary encUnary) ∧
    regular ∘ UnaryPair.unpack ∈ SharpP₁ ∧ maximumDegree ∘ UnaryPair.unpack ∈ SharpP₁ := by
  have reg := regular_of_allowed allowed
  have maxDeg := maximumDegree_of_allowed allowed
  exact ⟨reg, maxDeg, UnaryPair.unary_count reg, UnaryPair.unary_count maxDeg⟩

theorem first_difference_of_allowed (allowed : R ∈ SharpP encBits) :
    noIsolates 0 = 1 ∧ (∀ n ≥ 1, noIsolates n = u n - u (n-1)) ∧ UnaryComplete noIsolates :=
  ⟨noIsolates_zero.trans u_zero, fun _ hn => noIsolates_eq hn,
    noIsolates_of_allowed allowed, noIsolates_hard⟩

end GraphCounting.Wilf
