module

public import GraphCounting.Wilf.InsertionStripInputs
public import GraphCounting.Wilf.CostCutoff

/-! # Splitting the cycle tests

At an intermediate grid prefix only selected cycles have been assigned
points. All remaining cycles still use their indicators in the strip
tables. This avoids evaluating any sum over a family of assignments.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Cost
open GraphCounting.Wilf.Membership (M)

variable {n a h : ℕ} [Fact h.Prime] {σ : Equiv.Perm (Fin n)}
    {side : Cycles σ → Bool} {S : Finset ℕ}
    {B : Type} [CommRing B] (g : Fourier.Grid h B)

/-- The cycle test after choosing its grid point. -/
def gateAt (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h)
    (c : Cycles σ) (d : ℕ) := g.gate (sideSet n S (side c)) (x c) d

def prefixGate (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h)
    (chosen : Finset (Cycles σ)) (c : Cycles σ) (d : ℕ) : B :=
  if c ∈ chosen then gateAt g S side x c d else indicator side S c d

theorem split_prefix (hn : n < h) (hs : ∀ s ∈ S, s < n) (P : Pattern side a)
    (x : Cycles σ → ZMod h) (chosen : Finset (Cycles σ)) :
    evaluate P (prefixGate g S side x chosen) =
      ∑ y : Cycles σ → ZMod h with ∀ c ∈ chosen, y c = x c,
        evaluate P (gateAt g S side y) := by
  let points (c : Cycles σ) := if c ∈ chosen then {x c} else (univ : Finset (ZMod h))
  have completions : Fintype.piFinset points =
      univ.filter (fun y : Cycles σ → ZMod h => ∀ c ∈ chosen, y c = x c) := by
    ext y
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    exact forall_congr' fun c => by by_cases e : c ∈ chosen <;> simp [points, e]
  simp_rw [← value_eq, value]
  rw [← completions, sum_comm (s := Fintype.piFinset points)]
  refine sum_congr rfl fun f _ => ?_
  let d := cycleDegree (realize side a ⟨P,f⟩).val (σ := σ)
  have eq (c : Cycles σ) : prefixGate g S side x chosen c (d c) =
      ∑ j ∈ points c, g.gate (sideSet n S (side c)) j (d c) := by
    by_cases e : c ∈ chosen
    · simp [points, e, prefixGate, gateAt]
    · have small : ∀ s ∈ sideSet n S (side c), s < h :=
        fun s p => (hs s (mem_filter.mp p).1).trans hn
      have lt : d c < h := (degree_lt _ c).trans hn
      simp [points, e, prefixGate, indicator, g.sum_gate small lt]
  exact (prod_congr rfl fun c _ => eq c).trans (prod_univ_sum points _)

/-- The empty grid prefix carries the integer input W_P reduced in the
coefficient ring. -/
theorem split_input (hn : n < h) (hs : ∀ s ∈ S, s < n) (P : Pattern side a) :
    (input S P : B) = ∑ y : Cycles σ → ZMod h,
      (M n (fullType σ) : B) * evaluate P (gateAt g S side y) := by
  have eq := split_prefix g hn hs P (fun _ => 0) ∅
  simp only [notMem_empty, IsEmpty.forall_iff,
    implies_true, filter_true] at eq
  rw [input, Nat.cast_mul, ← mul_sum, ← eq]
  simp only [← value_eq, value, Nat.cast_sum, Nat.cast_prod, prefixGate, notMem_empty, ite_false]

open LaurentPolynomial
open scoped Classical

variable {A : Type} [CommRing A]

/-- Common multiplier on the pattern join, with the type weight suppressed. -/
def filterWeight (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :=
  ∏ c, g.normal * g.test (sideSet n S (side c)) (x c)

/-- The unfiltered Laurent monomial of a fixed graph. -/
def term (z : A) (side : Cycles σ → Bool) (x : Cycles σ → A) (G : Fixed σ) :=
  (C z)^(2 * Nat.card G.val.edgeSet) * (T (total G.val (side ∘ classOf σ) : ℤ) *
    ∏ c, C (x c) ^ cycleDegree G.val c : LaurentPolynomial A)

/-- The predicate specifies the patterns extending a chosen prefix. All
their graphs are included here, with no cutoff yet. -/
def prefixPhi (z : A) (x : Cycles σ → A) (extendsPrefix : Pattern side a → Prop) :=
  ∑ P : Pattern side a with extendsPrefix P,
    ∑ f : Assignment P, term z side x (realize side a ⟨P,f⟩)

theorem empty_phi (z : A) (side : Cycles σ → Bool) (x : Cycles σ → A) (a : ℕ) :
    prefixPhi z x (fun _ : Pattern side a => True) = phi (C z) side (fun c => C (x c)) := by
  rw [prefixPhi, filter_true, phi, ← Equiv.sum_comp (realize side a), Fintype.sum_sigma]
  rfl

variable (lift : B →+* A) (z : A) (extract : A →+ B)

theorem term_cut (he : ∀ j ≤ 2*n.choose 2, ∀ q, extract (z^j * lift q) = q)
    (k : ℕ) (side : Cycles σ → Bool) (S : Finset ℕ) (x : Cycles σ → ZMod h) (G : Fixed σ) :
    extract (costSum (n*k)
      (term z side (fun c => lift (g.point (x c))) G * C (lift (filterWeight g S side x)))) =
      if total G.val (side ∘ classOf σ) ≤ n*k then
        ∏ c, gateAt g S side x c (cycleDegree G.val c) else 0 := by
  let w := ∏ c, gateAt g S side x c (cycleDegree G.val c)
  have eq : term z side (fun c => lift (g.point (x c))) G * C (lift (filterWeight g S side x)) =
      C (z^(2 * Nat.card G.val.edgeSet) * lift w) * T (total G.val (side ∘ classOf σ) : ℤ) := by
    simp only [term, w, gateAt, Fourier.Grid.gate, filterWeight, prod_mul_distrib,
      map_prod, map_mul, map_pow]
    ac_rfl
  rw [eq, cutoff_term]
  split
  · exact he _ (ends_bound G.val) _
  · exact map_zero extract

/-- At every prefix the coefficient sum recovers precisely its retained
completions, evaluated by the strip tables. -/
theorem join_prefix (he : ∀ j ≤ 2*n.choose 2, ∀ q, extract (z^j * lift q) = q)
    (k : ℕ) (side : Cycles σ → Bool) (S : Finset ℕ) (x : Cycles σ → ZMod h)
    (extendsPrefix : Pattern side a → Prop) :
    extract (costSum (n*k) (prefixPhi z (fun c => lift (g.point (x c))) extendsPrefix *
      C (lift (filterWeight g S side x)))) =
      ∑ P : Pattern side a with extendsPrefix P ∧ patternCost P ≤ n*k,
        evaluate P (gateAt g S side x) := by
  rw [prefixPhi, ← filter_filter, sum_filter (fun P => patternCost P ≤ n*k)]
  simp only [sum_mul, map_sum, term_cut g lift z extract he, cost_eq, sum_ite_irrel,
    sum_const_zero, ← value_eq, value]

/-- At the empty prefix the same edge passes to the determinant (11.3). -/
theorem join_empty (he : ∀ j ≤ 2*n.choose 2, ∀ q, extract (z^j * lift q) = q)
    (a k : ℕ) (side : Cycles σ → Bool) (S : Finset ℕ) (x : Cycles σ → ZMod h) :
    extract (costSum (n*k)
      (phi (C z) side (fun c => C (lift (g.point (x c)))) * C (lift (filterWeight g S side x)))) =
      ∑ P : Pattern side a with patternCost P ≤ n*k, evaluate P (gateAt g S side x) := by
  simpa only [empty_phi, true_and] using join_prefix g lift z extract he k side S x
    (fun _ : Pattern side a => True)

end GraphCounting.Wilf.Insertion.Strip
