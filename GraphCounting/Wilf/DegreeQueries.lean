module

public import GraphCounting.Wilf.UnaryPair
public import GraphCounting.Wilf.IsolatedVertex
public import GraphCounting.Complexity.Batch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Query and input transformations for Corollaries 1.4 and 1.5

The unary pair is converted to the length-n degree word in one algorithm.
Hardness of the positive-degree problem uses a batch of prefix sums.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Degrees

def mask (n : ℕ) (test : ℕ → Bool) := (List.range n).map test

theorem mask_correct (n : ℕ) (test : ℕ → Bool) :
    R (mask n test) = count n (fun d => test d = true) := by
  simp only [R, mask, List.length_map, List.length_range]
  exact count_congr fun i hi => by rw [List.getElem?_map, List.getElem?_range hi]; simp

theorem mask_poly {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {test : α → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime (fun p => test p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a => mask (n a) (test a)) enc encBits :=
  listToBits.comp (mapWithInput (f := test) (ComputableInPolyTime.range.comp hn) ht)

theorem count_test {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {P : α → ℕ → Prop}
    [∀ a, DecidablePred (P a)] (h : R ∈ SharpP encBits)
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime (fun p => decide (P p.1 p.2)) (encProd enc encUnary) encBool) :
    (fun a => count (n a) (P a)) ∈ SharpP enc := by
  have hp := mask_poly (test := fun a d => decide (P a d)) hn ht
  have eq : R ∘ (fun a => mask (n a) (fun d => decide (P a d))) =
      fun a => count (n a) (P a) := by
    funext a
    rw [Function.comp_apply, mask_correct]
    exact count_congr fun _ _ => decide_eq_true_iff
  rw [← eq]
  exact SharpP.comp_mem h hp

end Degrees

noncomputable def regular (p : ℕ × ℕ) := Degrees.count p.1 (· = p.2)
noncomputable def maximumDegree (p : ℕ × ℕ) := Degrees.count p.1 (· ≤ p.2)

theorem regular_of_allowed (h : R ∈ SharpP encBits) :
    regular ∈ SharpP (encProd encUnary encUnary) :=
  Degrees.count_test (P := fun p d => d = p.2) h (fst _ _)
    (decide_eq' (snd _ _) (snd' (fst _ _)))

theorem maximumDegree_of_allowed (h : R ∈ SharpP encBits) :
    maximumDegree ∈ SharpP (encProd encUnary encUnary) :=
  Degrees.count_test (P := fun p d => d ≤ p.2) h (fst _ _)
    (unary_le' (snd _ _) (snd' (fst _ _)))

theorem noIsolates_of_allowed (h : R ∈ SharpP encBits) : noIsolates ∈ SharpP₁ :=
  Degrees.count_test (P := fun _ d => 1 ≤ d) h id' (unary_le' (const 1) (snd _ _))

/-- One block per old graph query. Replies have a quadratic bit bound
that follows from the graph quotient, independently of membership. -/
def positiveBatch : Batch encUnary encUnary u noIsolates where
  queries n := List.range (n+1)
  width n := n*n+1
  decode p := p.2.sum
  queries_poly := ComputableInPolyTime.range.comp (unary_add' id' (const 1))
  width_poly := unary_add' (unary_mul' id' id') (const 1)
  decode_poly := binary_sum.comp (snd _ _)
  size := by
    intro n j hj
    have le : j ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hj)
    apply (Nat.size_le_size (Degrees.count_le j (0 < ·))).trans
    exact (u_size j).trans (Nat.add_le_add_right (Nat.mul_le_mul le le) 1)
  correct n := (u_eq_sum n).symm

theorem noIsolates_hard_of_batches
    (hard : ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f u)) :
    ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f noIsolates) := by
  intro f hf
  obtain ⟨r⟩ := hard f hf
  exact ⟨r.trans positiveBatch⟩

end GraphCounting.Wilf
