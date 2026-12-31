module

public import GraphCounting.Wilf.MarkerGroups
public import GraphCounting.Wilf.PrimeForcing
public import GraphCounting.Wilf.LayerForcing

/-!
# A joint test for the four required families of parts

These checks operate on the numerical data of a cell. Their correctness
requires no reconstruction of the tuple in the cell. Every tuple
contributing to a passing cell has the prescribed layer unions, and
every tuple with those unions passes.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers

variable {ι : Type} [LinearOrder ι]

/-- Singleton and extra layers, including all three gcd sums. -/
def primeCheck (n : ℕ) (F V : Finset ι) (S K : ι → ℕ) (A : ι × ι → ℕ) : Bool :=
  ((∑ i ∈ F, K i) == (lower n).length) &&
  ((∑ i ∈ V, K i) == n) &&
  ((∑ i ∈ F, S i) == (lower n).sum) &&
  ((∑ i ∈ V, S i) == (active n).sum) &&
  (unionG F A == G (lower n)) &&
  (unionG V A == G (active n)) &&
  (unionCross F V S A == Markers.cross (lower n) (active n))

/-- Size, population, incidences with the active primes, and internal gcd. -/
def productCheck (n j : ℕ) (I V : Finset ι) (S K : ι → ℕ) (A : ι × ι → ℕ) : Bool :=
  ((∑ i ∈ I, K i) == (layer j n).length) &&
  ((∑ i ∈ I, S i) == (layer j n).sum) &&
  (unionCross I V S A == Markers.cross (layer j n) (active n)) &&
  (unionG I A == G (layer j n))

/-- The remaining three comparisons complete the table of all ten
within-layer and between-layer gcd sums. -/
def crossCheck (n : ℕ) (F E T : Finset ι) (S : ι → ℕ) (A : ι × ι → ℕ) : Bool :=
  (unionCross F E S A == Markers.cross (lower n) (layer 2 n)) &&
  (unionCross F T S A == Markers.cross (lower n) (layer 3 n)) &&
  (unionCross E T S A == Markers.cross (layer 2 n) (layer 3 n))

def layerCheck (n : ℕ) (F V E T : Finset ι) (S K : ι → ℕ) (A : ι × ι → ℕ) : Bool :=
  primeCheck n F V S K A && productCheck n 2 E V S K A && productCheck n 3 T V S K A &&
  crossCheck n F E T S A

variable [Fintype ι] {n j : ℕ} {A : ι × ι → ℕ} {S K : ι → ℕ} {f : ι → Multiset ℕ}
  (hn : 0 < n) (hf : f ∈ tuples S K) (ha : ∀ a ∈ triangle ι, entry f a = A a)

include hn hf ha

theorem primeCheck_iff (F V : Finset ι) :
    primeCheck n F V S K A = true ↔
      (∑ i ∈ F, f i) = (lower n : Multiset ℕ) ∧ (∑ i ∈ V, f i) = (active n : Multiset ℕ) := by
  obtain ⟨ss, cs, hs⟩ := tuple_group hf F
  obtain ⟨st, ct, ht⟩ := tuple_group hf V
  simp only [primeCheck, Bool.and_eq_true, beq_iff_eq, ← ss, ← cs, ← st, ← ct, unionG_eq ha,
    unionCross_of_tuples ha hf]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,low⟩,active⟩,between⟩
    apply force_prime_layers hn hs ht h₁ h₂ h₃ h₄
    rw [h₁, h₂, G_add, low, active, between, ← G_add, combined_minimum hn]
  · rintro ⟨h₁,h₂⟩
    simp [h₁, h₂, active_length hn]

theorem productCheck_iff (I V : Finset ι) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (vertices : (∑ i ∈ V, f i) = (active n : Multiset ℕ)) :
    productCheck n j I V S K A = true ↔ (∑ i ∈ I, f i) = (layer j n : Multiset ℕ) := by
  obtain ⟨size, card, large⟩ := tuple_group hf I
  simp only [productCheck, Bool.and_eq_true, beq_iff_eq, ← size, ← card,
    unionCross_of_tuples ha hf, unionG_eq ha, vertices]
  constructor
  · rintro ⟨⟨⟨count, total⟩, cross⟩, internal⟩
    exact force_product_layer hn hj hj' large (count.trans (layer_length j hn)) total cross internal
  · intro h
    simp [h]

/-- The entire test is equivalent to four exact multiset equalities. -/
theorem layerCheck_iff (F V E T : Finset ι) :
    layerCheck n F V E T S K A = true ↔
      (∑ i ∈ F, f i) = (lower n : Multiset ℕ) ∧
      (∑ i ∈ V, f i) = (active n : Multiset ℕ) ∧
      (∑ i ∈ E, f i) = (layer 2 n : Multiset ℕ) ∧
      (∑ i ∈ T, f i) = (layer 3 n : Multiset ℕ) := by
  simp only [layerCheck, Bool.and_eq_true, primeCheck_iff hn hf ha]
  constructor
  · rintro ⟨⟨⟨⟨lowerEq,activeEq⟩,edges⟩,triples⟩,_⟩
    exact ⟨lowerEq,activeEq,
      (productCheck_iff hn hf ha E V (by decide : 1 ≤ 2) (by decide) activeEq).mp edges,
      (productCheck_iff hn hf ha T V (by decide : 1 ≤ 3) (by decide) activeEq).mp triples⟩
  · rintro ⟨lowerEq,activeEq,edges,triples⟩
    refine ⟨⟨⟨⟨lowerEq,activeEq⟩,
      (productCheck_iff hn hf ha E V (by decide : 1 ≤ 2) (by decide) activeEq).mpr edges⟩,
      (productCheck_iff hn hf ha T V (by decide : 1 ≤ 3) (by decide) activeEq).mpr triples⟩, ?_⟩
    simp [crossCheck, unionCross_of_tuples ha hf, lowerEq, edges, triples]

end GraphCounting.Wilf.PrimeSearch
