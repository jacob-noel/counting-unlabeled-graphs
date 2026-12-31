module

public import GraphCounting.Wilf.LayerRead
public import GraphCounting.Wilf.LayerCells
import Mathlib.Tactic.FinCases

/-!
# The support family selected by a group of labels

A placed tuple partitions each product layer into classes. For any
subcollection of those classes, filter the original supports by membership
of their products. The multiset of the selected lengths is exactly the
image of this family, with each product occurring once. The singleton
layer uses the same statement as the pair and triple layers.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers

variable {ι : Type} {n j : ℕ} {f : ι → Multiset ℕ} {I : Finset ι}

/-- The supports whose products belong to the indicated classes. -/
def family (n j : ℕ) (f : ι → Multiset ℕ) (I : Finset ι) : Finset (Finset ℕ) :=
  ((active n).toFinset.powersetCard j).filter fun s => (∏ p ∈ s, p) ∈ ∑ i ∈ I, f i

theorem family_subset (n j : ℕ) (f : ι → Multiset ℕ) (I : Finset ι) :
    family n j f I ⊆ (active n).toFinset.powersetCard j :=
  filter_subset _ _

theorem mem_family {s : Finset ℕ} : s ∈ family n j f I ↔
    s ⊆ (active n).toFinset ∧ s.card = j ∧ (∏ p ∈ s, p) ∈ ∑ i ∈ I, f i := by
  simp only [family, mem_filter, mem_powersetCard, and_assoc]

theorem layer_one (n : ℕ) : (layer 1 n : Multiset ℕ) = (active n : Multiset ℕ) := by
  rw [layer_multiset, powersetCard_one, Finset.map_val, Multiset.map_map]
  simp [Function.comp_def, List.toFinset_val, (active_nodup n).dedup]

/-- An arbitrary submultiset of the layer is the family selected by
its exact membership test. -/
theorem family_products (sub : ∑ i ∈ I, f i ≤ (layer j n : Multiset ℕ)) :
    (∑ i ∈ I, f i) = supportProducts (family n j f I) := by
  have simple : (layer j n : Multiset ℕ).Nodup := layer_nodup j n
  have right : supportProducts (family n j f I) ≤ (layer j n : Multiset ℕ) := by
    rw [layer_multiset]
    exact Multiset.map_le_map (val_le_iff.mpr (family_subset n j f I))
  apply ((Multiset.nodup_of_le sub simple).ext (Multiset.nodup_of_le right simple)).mpr
  intro x
  constructor
  · intro hx
    have full := Multiset.mem_of_le sub hx
    rw [layer_multiset] at full
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp full
    exact Multiset.mem_map.mpr ⟨s, mem_val.mpr (mem_filter.mpr ⟨mem_val.mp hs, hx⟩), rfl⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_filter.mp (mem_val.mp hs)).2

variable [Fintype ι] {tier : ι → Fin 4} {a : Fin 4}

/-- Uniform form of the three nonzero placement conditions. -/
theorem placed.layer_eq (place : placed n tier f) (ha : 0 < a) :
    ∑ i ∈ group tier a, f i = (layer a.val n : Multiset ℕ) := by
  fin_cases a
  · exact absurd ha (by decide)
  · exact place.2.1.trans (layer_one n).symm
  · exact place.2.2.1
  · exact place.2.2.2

theorem placed.family_eq (place : placed n tier f) (ha : 0 < a) (hi : I ⊆ group tier a) :
    (∑ i ∈ I, f i) = supportProducts (family n a.val f I) := by
  apply family_products
  rw [← place.layer_eq ha]
  exact sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => Multiset.zero_le _

theorem placed.family_card (place : placed n tier f) (ha : 0 < a) (hi : I ⊆ group tier a) :
    (family n a.val f I).card = ∑ i ∈ I, (f i).card := by
  rw [← Multiset.card_sum, place.family_eq ha hi, supportProducts, Multiset.card_map, card_val]

end GraphCounting.Wilf.PrimeSearch
