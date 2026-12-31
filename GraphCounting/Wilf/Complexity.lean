module

public import GraphCounting.Complexity.Batch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Unary computation and the factorial in Burnside's formula

The input is a word of ones. Counts and intermediate arithmetic are in
binary. The statements below apply to any sequence whose product with
the factorial has a polynomial-time counting verifier.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM ComputableInPolyTime

/-- Deterministic polynomial bit time on unary inputs, writing a binary result. -/
def FP₁ : Set (ℕ → ℕ) := {f | ComputableInPolyTime f encUnary encNat}

theorem mem_FP₁_iff_machine {f : ℕ → ℕ} :
    f ∈ FP₁ ↔ ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength f encUnary encNat t s :=
  computableInPolyTime_def

/-- CSLib's verifier definition counts the accepting branches of a fixed
machine clocked by a polynomial in the unary argument itself. -/
theorem mem_SharpP₁_iff_machine {f : ℕ → ℕ} :
    f ∈ SharpP₁ ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
        (clock : Polynomial ℕ), machine.Nonblocking ∧ ∀ n,
          machine.HaltsWithin (clock.eval n) (Cfg.init machine.initial (encUnary n)) ∧
          machine.acceptCount (clock.eval n) (Cfg.init machine.initial (encUnary n)) =
            f n := by
  simpa only [encUnary_apply, List.length_replicate] using
    (mem_SharpP_iff_exists_machine (enc := encUnary) (f := f))

/-- Read the first binary answer, using zero on the empty list. -/
def factorialDecode (p : ℕ × List ℕ) : ℕ :=
  p.2.headD 0 / p.1.factorial

theorem factorialDecode_poly :
    ComputableInPolyTime factorialDecode (encProd encUnary (encList encNat)) encNat := by
  have answer := listHeadDWithInput (snd encUnary (encList encNat)) (const 0)
  have denominator := binary_factorial.comp (fst encUnary (encList encNat))
  exact binary_div' answer denominator

theorem factorialDecode_correct (n a : ℕ) :
    factorialDecode (n, [n.factorial * a]) = a :=
  Nat.mul_div_cancel_left a (Nat.factorial_pos n)

/-- A verifier for the factorial multiple supplies the polynomial width
of its only reply. The decoder is polynomial on all inputs. -/
theorem factorialBatch {u : ℕ → ℕ} (h : (fun n => n.factorial * u n) ∈ SharpP₁) :
    ∃ r : Batch encUnary encUnary u (fun n => n.factorial * u n),
      r.queries = fun n => [n] := by
  apply Batch.exists_with_queries h (read := factorialDecode)
  · exact (cons encUnary).comp (id'.prod (const []))
  · exact factorialDecode_poly
  · exact fun n => factorialDecode_correct n (u n)

/-- The deterministic direction requires only the counting verifier for
the factorial multiple, with no enumeration of isomorphism classes. -/
theorem mem_FP₁_of_factorial_mul {u : ℕ → ℕ}
    (h : (fun n => n.factorial * u n) ∈ SharpP₁) (hsub : SharpP₁ ⊆ FP₁) :
    u ∈ FP₁ := by
  obtain ⟨r, _⟩ := factorialBatch h
  exact r.computableInPolyTime (hsub h)

/-- The two obligations are separate. Hardness asks for actual batches
whose unary arguments are selected before seeing any replies. -/
theorem mem_FP₁_iff_of_batches {u : ℕ → ℕ}
    (mem : (fun n => n.factorial * u n) ∈ SharpP₁)
    (hard : ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f u)) :
    u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ := by
  refine ⟨fun hu f hf => ?_, mem_FP₁_of_factorial_mul mem⟩
  obtain ⟨r⟩ := hard f hf
  exact r.computableInPolyTime hu

end GraphCounting.Wilf
