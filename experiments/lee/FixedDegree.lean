import BoundedTime
import GraphCounting.Wilf.DegreeQueries

/-! # Fixed-degree instances from the bounded-radius verifier

The introduction uses regular graphs of fixed degree as an example.
Both masks below have radius at most the degree parameter, even
when the order is too small for that degree to occur.
-/

namespace GraphCounting.Wilf.Degrees.Bounded

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Insertion.Upper

private theorem count_fixed {k : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (bounded : ∀ d, P d → d ≤ k)
    (test : ComputableInPolyTime (fun x : ℕ × ℕ => decide (P x.2))
      (encProd encUnary encUnary) encBool) :
    (fun n => count n P) ∈ SharpP₁ := by
  let word (n : ℕ) := mask n (fun d => decide (P d))
  have time : ComputableInPolyTime word encUnary encBits :=
    mask_poly (test := fun _ d => decide (P d)) id' test
  have small (n : ℕ) : radius (word n).length (allowedSet (word n)) ≤ k := by
    apply Finset.sup_le
    intro d hd
    obtain ⟨lt,yes⟩ := Finset.mem_filter.mp hd
    have dn : d < n := by simpa [word,mask] using lt
    have ok : P d := by simpa [word,mask,List.getElem?_range dn] using yes
    exact (min_le_left _ _).trans (bounded d ok)
  have eq : restricted k ∘ word = fun n => count n P := by
    funext n
    rw [Function.comp_apply,restricted,ite_eq_left (small n)]
    unfold word
    rw [mask_correct]
    exact count_congr fun _ _ => decide_eq_true_iff
  rw [← eq]
  exact SharpP.comp_mem (restricted_mem k) time

theorem regular_fixed (k : ℕ) : (fun n => regular (n,k)) ∈ SharpP₁ :=
  count_fixed (k := k) (· = k) (fun _ h => le_of_eq h) (decide_eq' (snd _ _) (const k))

theorem maximumDegree_fixed (k : ℕ) : (fun n => maximumDegree (n,k)) ∈ SharpP₁ :=
  count_fixed (k := k) (· ≤ k) (fun _ h => h) (unary_le' (snd _ _) (const k))

end GraphCounting.Wilf.Degrees.Bounded

#print axioms GraphCounting.Wilf.Degrees.Bounded.regular_fixed
#print axioms GraphCounting.Wilf.Degrees.Bounded.maximumDegree_fixed
