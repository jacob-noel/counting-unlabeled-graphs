module

public import GraphCounting.Wilf.IncidenceCross

/-! # Unordered intersections inside a family of pairs

Order each pair of distinct supports by the numerical values of their
products. Every unordered comparison then occurs exactly once. On two
distinct two-sets the common support has size at most one, so the same
quotient as for vertex membership counts nonempty intersections.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

/-- One representative of each unordered comparison. -/
def comparisonsWithin (S : Finset (Finset ℕ)) : Finset (Finset ℕ × Finset ℕ) :=
  S.offDiag.filter fun z => (∏ p ∈ z.1, p) < ∏ p ∈ z.2, p

namespace Incidence

variable {n : ℕ} {S : Finset (Finset ℕ)}

/-- The two orientations have the same total for a symmetric statistic. -/
theorem double_sum (hS : S ⊆ (active n).toFinset.powersetCard 2)
    (f : Finset ℕ × Finset ℕ → ℕ) (symm : ∀ z, f z = f z.swap) :
    (∑ z ∈ S.offDiag, f z) = 2 * ∑ z ∈ comparisonsWithin S, f z := by
  let lt := fun z : Finset ℕ × Finset ℕ => (∏ p ∈ z.1, p) < ∏ p ∈ z.2, p
  have swapped {z} (h : z ∈ S.offDiag) : Prod.swap z ∈ S.offDiag := by
    obtain ⟨a, b, ne⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨b, a, ne.symm⟩
  have opposite {z} (h : z ∈ S.offDiag) : ¬lt z ↔ lt z.swap := by
    obtain ⟨a, b, ne⟩ := mem_offDiag.mp h
    have diff : (∏ p ∈ z.1, p) ≠ ∏ p ∈ z.2, p :=
      fun eq => ne (product_injective 2 n (hS a) (hS b) eq)
    simp only [lt, Prod.fst_swap, Prod.snd_swap]
    omega
  rw [← sum_filter_add_sum_filter_not S.offDiag lt, two_mul]
  apply congrArg ((∑ z ∈ comparisonsWithin S, f z) + ·)
  refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun z _ => symm z)
  · intro z hz
    obtain ⟨h, hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨swapped h, (opposite h).mp hl⟩
  · intro z hz
    obtain ⟨h, hl⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨swapped h, (opposite (swapped h)).mpr hl⟩

/-- Remove the diagonal of the ordered sum, then cancel both orientations. -/
theorem G_products (hS : S ⊆ (active n).toFinset.powersetCard 2) :
    G (supportProducts S) =
      ∑ z ∈ comparisonsWithin S, Nat.gcd (∏ p ∈ z.1, p) (∏ p ∈ z.2, p) := by
  let value := fun s : Finset ℕ => ∏ p ∈ s, p
  let f := fun z : Finset ℕ × Finset ℕ => Nat.gcd (value z.1) (value z.2)
  have diagonal : (∑ z ∈ S.diag, f z) = (supportProducts S).sum := by
    rw [sum_diag]
    simp only [f, Nat.gcd_self, sum_eq_multiset_sum, supportProducts, value]
  have split : orderedSum (supportProducts S) =
      (∑ z ∈ S.diag, f z) + ∑ z ∈ S.offDiag, f z := by
    rw [← sum_union (disjoint_diag_offDiag S), diag_union_offDiag]
    exact cross_products S S value value
  rw [diagonal, orderedSum_eq, double_sum hS f (fun _ => Nat.gcd_comm _ _)] at split
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel split)

/-- Equal two-sets are excluded by the comparison. -/
private theorem overlap {A B : Finset ℕ} (ha : A.card = 2) (hb : B.card = 2) (ne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  by_contra! h
  have eq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact ne (eq_of_subset_of_card_le (inter_eq_left.mp eq) (by omega))

end Incidence

variable {n : ℕ} {S : Finset (Finset ℕ)}

/-- Integer division of the within-class statistic counts intersecting
unordered pairs inside any union of pair labels. -/
theorem read_intersections (hn : 0 < n) (hS : S ⊆ (active n).toFinset.powersetCard 2) :
    G (supportProducts S) / P n =
      ((comparisonsWithin S).filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  have card := Incidence.class_card hn (by decide) hS
  have sub : comparisonsWithin S ⊆ S ×ˢ S := by
    intro z hz
    obtain ⟨a,b,_⟩ := mem_offDiag.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨a, b⟩
  have size := (card_le_card sub).trans (Incidence.comparisons card card)
  have shape : ∀ z ∈ comparisonsWithin S, z.1 ⊆ (active n).toFinset ∧
      z.2 ⊆ (active n).toFinset ∧ (z.1 ∩ z.2).card ≤ 1 := by
    intro z hz
    obtain ⟨a, b, ne⟩ := mem_offDiag.mp (mem_filter.mp hz).1
    obtain ⟨ha, ca⟩ := mem_powersetCard.mp (hS a)
    obtain ⟨hb, cb⟩ := mem_powersetCard.mp (hS b)
    exact ⟨ha, hb, Incidence.overlap ca cb ne⟩
  have eq := Incidence.intersection_digit (comparisonsWithin S) Prod.fst Prod.snd
    hn le_rfl (by decide) size shape
  rw [pow_one] at eq
  rw [Incidence.G_products hS, eq]
  apply congrArg Finset.card
  refine filter_congr ?_
  intro z hz
  rw [← card_pos]
  have := (shape z hz).2.2
  omega

/-- Equivalently, the directed count with the diagonal omitted is
exactly twice the quotient. -/
theorem twice_read_intersections (hn : 0 < n)
    (hS : S ⊆ (active n).toFinset.powersetCard 2) :
    2 * (G (supportProducts S) / P n) =
      (S.offDiag.filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  rw [read_intersections hn hS, card_filter, card_filter]
  symm
  exact Incidence.double_sum hS _ fun z => by simp [inter_comm]

end GraphCounting.Wilf.PrimeSearch
