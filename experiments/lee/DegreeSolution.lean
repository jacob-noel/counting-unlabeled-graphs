import DegreeSpecification
import Solution
import DegreeTheorems

/-! # The degree results on the public quotient

The proofs descend the degree test to isomorphism classes. The specification
tests all representatives. The following equivalence is the only change of
graph representation needed for the three results.
-/

namespace UnlabelledGraphs

open Cslib.Complexity Turing.MultiTapeTM
open GraphCounting

private theorem degreeCount_eq (n : ℕ) (S : ℕ → Prop) :
    degreeCount n S = Wilf.Degrees.count n S := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  induction q using Quotient.inductionOn with
  | _ G =>
    constructor
    · exact fun h => h G rfl
    · intro h H eq
      obtain ⟨e⟩ := Quotient.exact eq
      exact (Wilf.Degrees.passes_iff S e).mpr h

theorem allowed_degrees : R ∈ SharpP encBits := by
  have same : R = Wilf.R := funext fun mask => degreeCount_eq _ _
  rw [same]
  exact Wilf.allowed_degrees

theorem degree_counts :
    regular ∈ SharpP (encProd encUnary encUnary) ∧
    maximumDegree ∈ SharpP (encProd encUnary encUnary) ∧
    ∃ r m : ℕ → ℕ, r ∈ SharpP₁ ∧ m ∈ SharpP₁ ∧
      ∀ n k, r (pair n k) = regular (n,k) ∧ m (pair n k) = maximumDegree (n,k) := by
  have reg : regular = Wilf.regular := funext fun p => degreeCount_eq _ _
  have maxDeg : maximumDegree = Wilf.maximumDegree := funext fun p => degreeCount_eq _ _
  rw [reg, maxDeg]
  obtain ⟨hr, hm, hr', hm'⟩ := Wilf.degree_counts
  refine ⟨hr, hm, _, _, hr', hm', fun n k => ?_⟩
  have decode : Wilf.UnaryPair.unpack (pair n k) = (n,k) := Wilf.UnaryPair.unpack_pack (n,k)
  simp only [Function.comp_apply, decode, and_self]

theorem first_difference :
    noIsolates 0 = 1 ∧ (∀ n, u (n+1) = noIsolates (n+1) + u n) ∧
    noIsolates ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f noIsolates := by
  have same : noIsolates = Wilf.noIsolates := funext fun n => degreeCount_eq _ _
  rw [same]
  obtain ⟨zero,step,mem,hard⟩ := Wilf.first_difference
  refine ⟨zero,step,mem,fun f hf => ?_⟩
  obtain ⟨batch⟩ := hard f hf
  exact reduces_of_batch batch

end UnlabelledGraphs
