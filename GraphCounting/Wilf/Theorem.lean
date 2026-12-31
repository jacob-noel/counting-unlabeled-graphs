module

public import GraphCounting.Wilf.DiagonalBatch
public import GraphCounting.Wilf.Appendix
public import GraphCounting.Wilf.Semantics
public import GraphCounting.Wilf.Upper

/-! # Wilf's graph enumeration question and unary counting

The input to the graph oracle is only a vertex count. The same nonadaptive
reduction works for every input length of a fixed unary counting problem.
A single graph interval supplies all the capped sums used for all the
class tables. All decoding uses binary integer arithmetic.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Cslib.Complexity Turing.MultiTapeTM

/-- Every unary counting function has an answer-independent batch to the
cycle gcd table with two unary indices. -/
theorem Z_hard : TableHard Z :=
  table_hard_of_cells Appendix.positive_Z.cells HeadWindow.presents

theorem D_hard : TableHard D :=
  table_hard_of_cells Appendix.positive_D.cells HeadWindow.presents

/-- Appendix A, with both unary indices in the query encoding. -/
theorem derangement_tables_complete :
    (Function.uncurry D ∈ SharpP (encProd encUnary encUnary) ∧ TableHard D) ∧
    (Function.uncurry Z ∈ SharpP (encProd encUnary encUnary) ∧ TableHard Z) :=
  ⟨⟨Appendix.D_mem, D_hard⟩, ⟨Appendix.Z_mem, Z_hard⟩⟩

/-- Appendix A on the single unary index used in §1.2. -/
theorem derangement_unary_complete :
    UnaryComplete (Function.uncurry D ∘ UnaryPair.unpack) ∧
    UnaryComplete (Function.uncurry Z ∘ UnaryPair.unpack) := by
  obtain ⟨⟨d,hd⟩,⟨z,hz⟩⟩ := derangement_tables_complete
  exact ⟨UnaryPair.complete d hd,UnaryPair.complete z hz⟩

/-- The batch to ordinary graph sizes, with no parameters or marks on graphs. -/
theorem graph_hard : ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f u) := by
  intro f hf
  obtain ⟨_,_,_,_,batch,_⟩ := Query.diagonal_batch hf
  exact ⟨batch⟩

theorem graph_hard_oracle {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    CountingTuringReducible encUnary encUnary f u := by
  obtain ⟨batch⟩ := graph_hard f hf
  exact batch.toCountingTuring

/-- Multiplying the graph count by n! gives a complete unary counting function. -/
theorem factorial_mul_u_complete : UnaryComplete (fun n => n.factorial * u n) := by
  obtain ⟨s, _⟩ := graphBatch
  refine ⟨factorial_mul_u_mem, fun f hf => ?_⟩
  obtain ⟨r⟩ := graph_hard f hf
  exact ⟨r.trans s⟩

/-- Polynomial-time graph enumeration is equivalent to deterministic
polynomial-time evaluation of all unary counting functions. -/
theorem wilf_iff : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ :=
  mem_FP₁_iff_of_batches factorial_mul_u_mem graph_hard

/-- Each unary counting problem has a fixed deterministic machine
if and only if graph enumeration has one. -/
theorem W1_graph_iff : W1 u ↔ ∀ f ∈ SharpP₁, W1 f := by
  simp only [W1_iff]
  exact wilf_iff

/-- The conjecture in negative form, with no class separation assumed. -/
theorem no_W1_iff : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ :=
  not_congr (W1_iff.trans wilf_iff)

/-- The positive statement with the graph quotient and machine encodings
displayed explicitly. -/
theorem graph_quotient_iff :
    ComputableInPolyTime (fun n => Nat.card (Quotient (graphIso n))) encUnary encNat ↔
      ∀ f ∈ SharpP encUnary, ComputableInPolyTime f encUnary encNat :=
  wilf_iff

end GraphCounting.Wilf
