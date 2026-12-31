module

public import GraphCounting.Wilf.IncidenceQuotient

/-! # Incidences between two product layers

Compare arbitrary subfamilies, for example the supports of two fixed
labels. A common support as large as the smaller support is equivalent
to containment. This covers all three pairs of distinct layers.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

/-- Cycle lengths belonging to a chosen family of supports. -/
def supportProducts (S : Finset (Finset ℕ)) : Multiset ℕ :=
  S.val.map (fun s => ∏ p ∈ s, p)

namespace Incidence

variable {n j k : ℕ} {S T : Finset (Finset ℕ)}

theorem class_card (hn : 0 < n) (hj : j ≤ 3)
    (hS : S ⊆ (active n).toFinset.powersetCard j) : S.card ≤ n^3 := by
  have h := card_le_card hS
  rw [card_powersetCard, List.toFinset_card_of_nodup (active_nodup n), active_length hn] at h
  exact h.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn hj))

theorem comparisons {α β : Type*} {U : Finset α} {V : Finset β}
    (hu : U.card ≤ n^3) (hv : V.card ≤ n^3) : (U ×ˢ V).card ≤ n^6 := by
  rw [card_product, show 6 = 3 + 3 by decide, pow_add]
  exact Nat.mul_le_mul hu hv

theorem cross_products {α β : Type*} (U : Finset α) (V : Finset β)
    (a : α → ℕ) (b : β → ℕ) :
    Markers.cross (U.val.map a) (V.val.map b) =
      ∑ z ∈ U ×ˢ V, Nat.gcd (a z.1) (b z.2) := by
  rw [sum_product]
  simp only [Markers.cross, gcdSum, Multiset.map_map, sum_eq_multiset_sum, Function.comp_def]

private theorem full_intersection {A B : Finset ℕ} (ha : A.card = j) :
    (A ∩ B).card = j ↔ A ⊆ B := by
  constructor
  · intro h
    exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (ha.le.trans h.ge))
  · intro h
    rw [inter_eq_left.mpr h, ha]

/-- The index sets need not themselves be supports. In particular the
first class may be indexed directly by individual primes. -/
theorem subset_digit {α β : Type*} (U : Finset α) (V : Finset β)
    (A : α → Finset ℕ) (B : β → Finset ℕ)
    (hn : 0 < n) (hj : 1 ≤ j) (hj' : j ≤ 2)
    (ht : (U ×ˢ V).card ≤ n^6)
    (ha : ∀ a ∈ U, A a ⊆ (active n).toFinset ∧ (A a).card = j)
    (hb : ∀ b ∈ V, B b ⊆ (active n).toFinset) :
    Markers.cross (U.val.map fun a => ∏ p ∈ A a, p) (V.val.map fun b => ∏ p ∈ B b, p) /
      P n ^ j = ((U ×ˢ V).filter fun z => A z.1 ⊆ B z.2).card := by
  rw [cross_products]
  have shape : ∀ z ∈ U ×ˢ V, A z.1 ⊆ (active n).toFinset ∧ B z.2 ⊆ (active n).toFinset ∧
      (A z.1 ∩ B z.2).card ≤ j := by
    intro z hz
    obtain ⟨hu, hv⟩ := mem_product.mp hz
    obtain ⟨h, hc⟩ := ha z.1 hu
    exact ⟨h, hb z.2 hv, (card_le_card inter_subset_left).trans hc.le⟩
  rw [intersection_digit (U ×ˢ V) (fun z => A z.1) (fun z => B z.2) hn hj (by omega) ht shape]
  exact congrArg Finset.card (filter_congr fun z hz =>
    full_intersection (ha z.1 (mem_product.mp hz).1).2)

end Incidence

variable {n j k : ℕ} {S T : Finset (Finset ℕ)}

/-- Singleton-to-pair, singleton-to-triple and pair-to-triple
containment counts from the corresponding cross statistics. -/
theorem read_containment (hn : 0 < n) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ 3)
    (hS : S ⊆ (active n).toFinset.powersetCard j)
    (hT : T ⊆ (active n).toFinset.powersetCard k) :
    Markers.cross (supportProducts S) (supportProducts T) / P n ^ j =
      ((S ×ˢ T).filter fun z => z.1 ⊆ z.2).card := by
  apply Incidence.subset_digit S T id id hn hj (by omega)
  · exact Incidence.comparisons (Incidence.class_card hn (by omega) hS)
      (Incidence.class_card hn hk hT)
  · exact fun _ hs => mem_powersetCard.mp (hS hs)
  · exact fun _ ht => (mem_powersetCard.mp (hT ht)).1

/-- The version where the vertex class is a set of primes. -/
theorem read_membership {U : Finset ℕ} (hn : 0 < n) (hk : k ≤ 3)
    (hU : U ⊆ (active n).toFinset) (hT : T ⊆ (active n).toFinset.powersetCard k) :
    Markers.cross U.val (supportProducts T) / P n =
      ((U ×ˢ T).filter fun z => z.1 ∈ z.2).card := by
  have size : U.card ≤ n^3 := by
    have h := card_le_card hU
    rw [List.toFinset_card_of_nodup (active_nodup n), active_length hn] at h
    exact h.trans (Nat.le_self_pow (by decide) _)
  have eq := Incidence.subset_digit U T (fun p => {p}) id hn le_rfl (by decide)
    (Incidence.comparisons size (Incidence.class_card hn hk hT))
    (fun _ hp => ⟨singleton_subset_iff.mpr (hU hp), card_singleton _⟩)
    (fun _ ht => (mem_powersetCard.mp (hT ht)).1)
  simpa [supportProducts] using eq

end GraphCounting.Wilf.PrimeSearch
