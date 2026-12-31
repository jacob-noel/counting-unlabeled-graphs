module

public import GraphCounting.Wilf.SingletonSieve
public import GraphCounting.Wilf.ClassCellBatch
public import GraphCounting.Wilf.CappedGraph
public import GraphCounting.Wilf.Aggregate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # From positive cells to the joint gcd table

Choose the two marker primes using the largest original class size, once
for all shifts. Nonnegative and negative terms have binary magnitudes.
Each side is summed over a fixed-dimensional box before subtraction.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-- Shared interface for the capped sums and the two tables in Appendix A. -/
def PositiveOracle (table : ℕ → ℕ → ℕ) : Prop :=
  ∀ {X ι : Type} [Fintype ι] [LinearOrder ι] {src : X ↪ List Bool} {B : X → ℕ}
    {S K : X → ι → ℕ} {A : X → ι × ι → ℕ},
    ComputableInPolyTime B src encUnary →
    (∀ i, ComputableInPolyTime (fun x => S x i) src encUnary) →
    (∀ i, ComputableInPolyTime (fun x => K x i) src encUnary) →
    (∀ a, ComputableInPolyTime (fun x => A x a) src encUnary) →
    (∀ x, 0 < B x) → (∀ x i, S x i ≤ B x) →
    FromTable table src (fun x => positiveCell (S x) (K x) (A x))

theorem positive_caps : PositiveOracle Capped.count := by
  intro X ι _ _ src B S K A
  exact positiveCellBatch

variable {X ι : Type} [Fintype ι] [LinearOrder ι] {src : X ↪ List Bool}
  {B : X → ℕ} {S K h : X → ι → ℕ} {A : X → ι × ι → ℕ}
  {table : ℕ → ℕ → ℕ}

noncomputable def classBound (S : ι → ℕ) : ℕ :=
  Capped.greatest (2 :: (univ : Finset ι).toList.map S)

omit [LinearOrder ι] in
theorem classBound_spec (s : ι → ℕ) : 2 ≤ classBound s ∧ ∀ i, s i ≤ classBound s := by
  have le := (Capped.greatest_spec (List.cons_ne_nil 2 ((univ : Finset ι).toList.map s))).2
  exact ⟨le 2 List.mem_cons_self, fun i => le _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (by simp : i ∈ (univ : Finset ι).toList)))⟩

omit [LinearOrder ι] in
theorem classBound_poly (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary) :
    ComputableInPolyTime (fun x => classBound (S x)) src encUnary :=
  Capped.greatest_poly ((ComputableInPolyTime.cons encUnary).comp ((const 2).prod
    (mapConst (univ : Finset ι).toList (f := S) (fun i _ => hs i))))

omit [Fintype ι] in
theorem newPairs_poly (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (hh : ∀ i, ComputableInPolyTime (fun x => h x i) src encUnary) (a : ι × ι) :
    ComputableInPolyTime (fun x => newPairs (K x) (h x) a) src encUnary := by
  by_cases eq : a.1 = a.2
  · simp only [newPairs, ite_eq_left eq, Nat.choose_two_right]
    have pairs := unary_div' (unary_mul' (hh a.1) (unary_sub' (hh a.1) (const 1))) (const 2)
    exact unary_add' pairs (unary_mul' (hh a.1) (hk a.1))
  · simp only [newPairs, ite_eq_right eq]
    exact unary_add' (unary_mul' (hh a.1) (unary_add' (hh a.2) (hk a.2)))
      (unary_mul' (hh a.2) (hk a.1))

theorem marked_batch (positive : PositiveOracle table)
    (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (hh : ∀ i, ComputableInPolyTime (fun x => h x i) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x) :
    FromTable table src (fun x => markedCell (S x) (K x) (A x) (h x)) := by
  have added := newPairs_poly (K := fun x => K x - h x) (h := h)
    (fun i => unary_sub' (hk i) (hh i)) hh
  have read := positive (S := fun x => S x - h x) (K := fun x => K x - h x)
    (A := fun x => A x - newPairs (K x-h x) (h x)) hb
    (fun i => unary_sub' (hs i) (hh i)) (fun i => unary_sub' (hk i) (hh i))
    (fun a => unary_sub' (ha a) (added a)) pos (fun x i => (Nat.sub_le _ _).trans (sb x i))
  have counts := ClassPairs.all_poly univ (fun x i => h x i ≤ S x i ∧ h x i ≤ K x i)
    (fun i => decide_and (unary_le' (hh i) (hs i)) (unary_le' (hh i) (hk i)))
  have matrix := ClassPairs.all_poly (triangle ι)
    (fun x a => newPairs (K x-h x) (h x) a ≤ A x a) (fun a => unary_le' (added a) (ha a))
  have fit : ComputableInPolyTime
      (fun x => decide (fitsShift (S x) (K x) (A x) (h x))) src encBool := by
    apply (bool_and' counts matrix).of_enc_eq
    intro x
    simp [fitsShift]
  have weight := binary_prod_poly univ (a := fun x i => (S x i).choose (h x i))
    (fun i => binary_choose' (hs i) (hh i))
  apply read.post (d := fun p => if fitsShift (S p.1) (K p.1) (A p.1) (h p.1)
    then choices (S p.1) (h p.1) * p.2 else 0)
  have input := fst src encNat
  exact ite_decide (fit.comp input)
    (binary_mul' (weight.comp input) (snd src encNat)) (const 0)

noncomputable def parityMass (s k : ι → ℕ) (a : ι × ι → ℕ) (r : ℕ) :=
  ∑ v ∈ Fintype.piFinset (fun _ : ι => range (classBound s + 1)),
    if (∑ i, v i) % 2 = r then markedCell s k a v else 0

theorem parityMass_eq (s k : ι → ℕ) (a : ι × ι → ℕ) :
    parityMass s k a 0 - parityMass s k a 1 = cell s k a := by
  have eq : (parityMass s k a 0 : ℤ) - parityMass s k a 1 = cell s k a := by
    rw [← singleton_sieve (classBound_spec s).2, parityMass, parityMass,
      Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (∑ i, v i) with e | e <;> simp [e]
  omega

theorem parity_batch (positive : PositiveOracle table)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary) (r : ℕ) :
    FromTable table src (fun x => parityMass (S x) (K x) (A x) r) := by
  have bound := classBound_poly (S := S) hs
  have input := fst src (encPi (Index := ι) encUnary)
  have coord (i : ι) := (pi_apply encUnary i).comp (snd src (encPi encUnary))
  have read := marked_batch (X := X × (ι → ℕ)) (src := encProd src (encPi encUnary))
    (S := S ∘ Prod.fst) (K := K ∘ Prod.fst) (A := A ∘ Prod.fst)
    (h := Prod.snd) (B := (fun x => classBound (S x)) ∘ Prod.fst) positive (bound.comp input)
    (fun i => (hs i).comp input) (fun i => (hk i).comp input)
    (fun a => (ha a).comp input) coord
    (fun p => lt_of_lt_of_le (by decide) (classBound_spec (S p.1)).1)
    (fun p => (classBound_spec (S p.1)).2)
  have parity := unary_mod' (sum_poly univ (a := Prod.snd) coord) (const 2)
  have keep := decide_eq' parity (const r)
  unfold parityMass
  apply FromTable.sum_all (unary_add' bound (const 1))
    (F := fun p => if (∑ i, p.2 i) % 2 = r then markedCell (S p.1) (K p.1) (A p.1) p.2 else 0)
  exact read.post (d := fun p => if (∑ i, p.1.2 i) % 2 = r then p.2 else 0)
    (ite_decide (keep.comp (fst _ encNat)) (snd _ encNat) (const 0))

/-- The exact interface required by the incidence construction. -/
def CellOracle (table : ℕ → ℕ → ℕ) : Prop :=
  ∀ {Y α : Type} [Fintype α] [LinearOrder α] {s : Y ↪ List Bool}
    {sizes counts : Y → α → ℕ} {matrix : Y → α × α → ℕ},
    (∀ i, ComputableInPolyTime (fun y => sizes y i) s encUnary) →
    (∀ i, ComputableInPolyTime (fun y => counts y i) s encUnary) →
    (∀ a, ComputableInPolyTime (fun y => matrix y a) s encUnary) →
    FromTable table s (fun y => cell (sizes y) (counts y) (matrix y))

/-- Lemma 4.2, including the removal of singleton cycles. -/
theorem PositiveOracle.cells (positive : PositiveOracle table) : CellOracle table := by
  intro Y α _ _ s sizes counts matrix hs hk ha
  have read := parity_batch (S := sizes) (K := counts) (A := matrix) positive hs hk ha
  simpa only [parityMass_eq] using (read 0).sub (read 1)

theorem capped_cells : CellOracle Capped.count := positive_caps.cells

end GraphCounting.Wilf.Markers
