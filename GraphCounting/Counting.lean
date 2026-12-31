module

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Characterization
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-! Unary counting and answer-independent reductions, with binary integer replies. -/

@[expose] public section

namespace GraphCounting

open Cslib.Complexity Turing.MultiTapeTM

/-- Counting on the input consisting of n ones. -/
abbrev SharpP₁ : Set (ℕ → ℕ) := SharpP encUnary

theorem unary_output_bound {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    ∃ p : Polynomial ℕ, ∀ n, f n ≤ 2 ^ p.eval n := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hf
  exact ⟨p, fun n => by simpa using hp n⟩

/-- A truth-table reduction. The query list and reply width depend only on the
input. The decoder takes the original input and the entire list of answers. -/
structure Batch {α β : Type} (src : α ↪ List Bool) (dst : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℕ) where
  queries : α → List β
  width : α → ℕ
  decode : α × List ℕ → ℕ
  queries_poly : ComputableInPolyTime queries src (encList dst)
  width_poly : ComputableInPolyTime width src encUnary
  decode_poly : ComputableInPolyTime decode (encProd src (encList encNat)) encNat
  size : ∀ a, ∀ b ∈ queries a, (g b).size ≤ width a
  correct : ∀ a, decode (a, (queries a).map g) = f a

/-- The witness above also implements a counting reduction in CSLib's oracle model. -/
theorem Batch.toCountingTuring {α β : Type} {src : α ↪ List Bool} {dst : β ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ} (r : Batch src dst f g) :
    CountingTuringReducible src dst f g :=
  PolyTimeOracleProgram.of_batchNatBits r.queries r.width r.decode
    r.queries_poly r.width_poly r.decode_poly r.size r.correct

/-- Completeness under nonadaptive reductions whose queries are unary integers. -/
def UnaryComplete (g : ℕ → ℕ) : Prop :=
  g ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f g)

end GraphCounting
