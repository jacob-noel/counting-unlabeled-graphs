module

public import GraphCounting.Wilf.LayerCheckTime
public import GraphCounting.Wilf.LayerMass
public import GraphCounting.Wilf.Aggregate
import Mathlib.Algebra.BigOperators.Fin

/-! # Counting a selected cell after forcing the four families of parts

The coordinate set contains the two class vectors and the upper
triangle of the gcd matrix. Each tuple therefore determines exactly
one vector of coordinates, including on empty classes.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Layer zero contains the primes below the active interval. -/
def group (tier : ι → Fin 4) (j : Fin 4) := univ.filter fun i => tier i = j

def placed (n : ℕ) (tier : ι → Fin 4) (f : ι → Multiset ℕ) : Prop :=
  (∑ i ∈ group tier 0, f i) = (lower n : Multiset ℕ) ∧
  (∑ i ∈ group tier 1, f i) = (active n : Multiset ℕ) ∧
  (∑ i ∈ group tier 2, f i) = (layer 2 n : Multiset ℕ) ∧
  (∑ i ∈ group tier 3, f i) = (layer 3 n : Multiset ℕ)

omit [LinearOrder ι] in
theorem placed.total {n : ℕ} {tier : ι → Fin 4} {f : ι → Multiset ℕ}
    (h : placed n tier f) : ∑ i, f i = allParts n := by
  have eq : ∑ j, ∑ i ∈ group tier j, f i = ∑ i, f i :=
    sum_fiberwise_of_maps_to (g := tier) (fun _ _ => mem_univ _) _
  rw [← eq, Fin.sum_univ_four, h.1, h.2.1, h.2.2.1, h.2.2.2, allParts]

abbrev Coord (ι : Type) [Fintype ι] [LinearOrder ι] :=
  ι ⊕ ι ⊕ ↥(triangle ι)

abbrev Record (ι : Type) [Fintype ι] [LinearOrder ι] := Coord ι → ℕ

namespace Record

def sizes (r : Record ι) (i : ι) := r (.inl i)
def counts (r : Record ι) (i : ι) := r (.inr (.inl i))
def matrix (r : Record ι) (a : ι × ι) :=
  if h : a ∈ triangle ι then r (.inr (.inr ⟨a,h⟩)) else 0

def ofTuple (f : ι → Multiset ℕ) : Record ι
  | .inl i => (f i).sum
  | .inr (.inl i) => (f i).card
  | .inr (.inr a) => entry f a.val

theorem eq_iff {r : Record ι} {f : ι → Multiset ℕ} :
    ofTuple f = r ↔ (∀ i, (f i).sum = sizes r i) ∧ (∀ i, (f i).card = counts r i) ∧
      ∀ a ∈ triangle ι, entry f a = matrix r a := by
  constructor
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun a ha => by rw [matrix, dite_eq_left ha]; rfl⟩
  · rintro ⟨s,k,d⟩
    funext z
    rcases z with i | i | ⟨a,ha⟩
    · exact s i
    · exact k i
    · simpa only [ofTuple, matrix, dite_eq_left ha] using d a ha

noncomputable def members (r : Record ι) : Finset (ι → Multiset ℕ) :=
  (tuples (sizes r) (counts r)).filter fun f => ∀ a ∈ triangle ι, entry f a = matrix r a

theorem mem_members {r : Record ι} {f : ι → Multiset ℕ} :
    f ∈ members r ↔ ofTuple f = r ∧ ∀ i, ∀ x ∈ f i, 2 ≤ x := by
  rw [members, mem_filter, mem_tuples, eq_iff]
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1, fun i => (h.1 i).2.1, h.2⟩, fun i => (h.1 i).2.2⟩,
    fun h => ⟨fun i => ⟨h.1.1 i, h.1.2.1 i, h.2 i⟩, h.1.2.2⟩⟩

def check (n : ℕ) (tier : ι → Fin 4) (r : Record ι) :=
  layerCheck n (group tier 0) (group tier 1) (group tier 2) (group tier 3)
    (sizes r) (counts r) (matrix r)

theorem check_iff {n : ℕ} (hn : 0 < n) (tier : ι → Fin 4) {r : Record ι}
    {f : ι → Multiset ℕ} (hf : f ∈ members r) :
    check n tier r = true ↔ placed n tier f :=
  layerCheck_iff hn (mem_filter.mp hf).1 (mem_filter.mp hf).2 _ _ _ _

noncomputable def count (n : ℕ) (tier : ι → Fin 4) (r : Record ι) : ℕ :=
  if check n tier r then correctCell n (sizes r) (cell (sizes r) (counts r) (matrix r)) else 0

theorem count_eq {n : ℕ} (hn : 0 < n) (tier : ι → Fin 4) (r : Record ι) :
    letI := Classical.propDecidable
    count n tier r = #{f ∈ members r | placed n tier f} := by
  classical
  unfold count
  split
  · next pass =>
    have ok : ∀ f ∈ members r, placed n tier f :=
      fun _ hf => (check_iff hn tier hf).mp pass
    rw [filter_true_of_mem ok]
    exact correctCell_eq fun f hf ha => (ok f (mem_filter.mpr ⟨hf,ha⟩)).total
  · next fail =>
    symm
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨h, place⟩ := mem_filter.mp hf
    exact fail ((check_iff hn tier h).mpr place)

end Record
end GraphCounting.Wilf.PrimeSearch
