module

public import Specification
public import GraphCounting.Counting
import GraphCounting.Wilf.Membership
import GraphCounting.Wilf.Theorem
import Mathlib.Data.Nat.Size

/-! # The graph certificate in the language of the specification -/

namespace UnlabelledGraphs

open Turing.MultiTapeTM

/-- The batch computes a width in unary. The polynomial bound on its
output length thus bounds the bit length of every binary reply. -/
public theorem reduces_of_batch {f g : ℕ → ℕ}
    (b : GraphCounting.Batch encUnary encUnary f g) : Reduces f g := by
  obtain ⟨p, hp⟩ := b.width_poly.polyBounded_length.exists_polynomial
  simp only [encUnary_apply, List.length_replicate] at hp
  refine ⟨b.queries, b.decode, p, b.queries_poly, b.decode_poly, ?_, b.correct⟩
  intro n q hq
  simpa only [encNat_apply, Nat.size_eq_bits_len] using (b.size n q hq).trans (hp n)

public section

theorem membership : u ∈ SharpP₁ :=
  GraphCounting.Wilf.u_mem

theorem hardness : ∀ f ∈ SharpP₁, Reduces f u := by
  intro f hf
  obtain ⟨batch⟩ := GraphCounting.Wilf.graph_hard f hf
  exact reduces_of_batch batch

theorem completeness : u ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f u :=
  ⟨membership, hardness⟩

theorem wilf : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ :=
  GraphCounting.Wilf.wilf_iff

theorem conjecture : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ :=
  GraphCounting.Wilf.no_W1_iff

end

end UnlabelledGraphs
