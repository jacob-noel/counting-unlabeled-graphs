module

public import GraphCounting.Wilf.ClassCellMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Decoding a single positive class cell

The position in base 2^L is the interaction exponent divided by L.
Reading the two-prime digits of this position recovers exactly the
upper triangle. The permutation count bounds the entire digit sum.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset GraphCounting.Wilf.Membership

variable {r B : ℕ} {S K : Fin r → ℕ} {A : Fin r × Fin r → ℕ} {f : Fin r → Multiset ℕ}

private theorem positive_cross {s t : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x) :
    cross s t ≤ s.sum * t.sum := by
  have row (a : ℕ) : gcdSum a t ≤ t.sum :=
    Multiset.sum_map_le_sum (Nat.gcd a) fun x hx => Nat.gcd_le_right a (ht _ hx)
  have card : s.card ≤ s.sum := by simpa using Multiset.card_nsmul_le_sum (a := 1) hs
  apply le_trans _ (Nat.mul_le_mul_right t.sum card)
  simpa [cross] using Multiset.sum_map_le_sum_map (s := s)
    (fun x => gcdSum x t) (fun _ => t.sum) (fun x _ => row x)

theorem positive_entry_bound (sb : ∀ i, S i ≤ B) (hf : f ∈ positiveTuples S K)
    (a : Fin r × Fin r) : entry f a ≤ B^2 := by
  have h := mem_positiveTuples.mp hf
  have bound (i j : Fin r) : cross (f i) (f j) ≤ B^2 := by
    rw [sq]
    exact (positive_cross (h i).2.2 (h j).2.2).trans
      (Nat.mul_le_mul ((h i).1.le.trans (sb i)) ((h j).1.le.trans (sb j)))
  unfold entry
  split
  · have le : orderedSum (f a.1) ≤ B^2 := bound a.1 a.1
    rw [orderedSum_eq] at le
    omega
  · exact bound _ _

/-- The sum over all tuples is already bounded by the order of the
product group, so (4.5) rules out carries in every cell at once. -/
theorem positive_mass_le {ι : Type} [Fintype ι] (S K : ι → ℕ) :
    (∑ f ∈ positiveTuples S K, ∏ i, M (S i) (f i)) ≤ ∏ i, (S i).factorial := by
  classical
  unfold positiveTuples
  rw [← prod_univ_sum (fun i => (partitions (S i)).filter fun s => s.card = K i)
    (fun i => M (S i))]
  apply prod_le_prod
  intro i _
  have total := sum_fullType (S i) (fun _ => (1 : ℕ))
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one] at total
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans_eq total.symm

theorem positive_mass_lt (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B) (K : Fin r → ℕ) :
    (∑ f ∈ positiveTuples S K, ∏ i, M (S i) (f i)) < 2^scale r B := by
  have fac : B.factorial ≤ 2^(B^2) := by
    rw [sq, pow_mul]
    exact (Nat.factorial_le_pow B).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  calc
    _ ≤ ∏ i, (S i).factorial := positive_mass_le S K
    _ ≤ ∏ _ : Fin r, 2^(B^2) := prod_le_prod fun i _ => (Nat.factorial_le (sb i)).trans fac
    _ = 2^(r*B^2) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm (B^2)]
    _ < 2^scale r B := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [scale, Nat.mul_assoc]
      have := Nat.mul_pos hr (Nat.pow_pos (n := 2) hB)
      omega

def position (B : ℕ) (A : Fin r × Fin r → ℕ) : ℕ :=
  code (classMarker r B) A / scale r B

theorem position_eq (hr : 0 < r) (hB : 0 < B) (A : Fin r × Fin r → ℕ) :
    scale r B * position B A = code (classMarker r B) A := by
  unfold position
  apply Nat.mul_div_cancel'
  apply dvd_sum
  intro a ha
  apply dvd_mul_of_dvd_left
  rw [weight, classMarker, gcd_marker (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (primes_lt hr hB) _ (mem_triangle.mp ha)]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem position_iff (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (ab : ∀ a ∈ triangle (Fin r), A a ≤ B^2) (hf : f ∈ positiveTuples S K) :
    position B (entry f) = position B A ↔ ∀ a ∈ triangle (Fin r), entry f a = A a := by
  constructor
  · intro same a ha
    have readPos (D : Fin r × Fin r → ℕ) (bd : ∀ a ∈ triangle (Fin r), D a ≤ B^2) :
        read (rowPrime r B) (columnPrime r B) (position B D)
          a.1.val (r-1-a.2.val) = D a :=
      read_entry hr hB (fun _ h => mem_triangle.mp h) bd ha
    exact (readPos _ (fun a _ => positive_entry_bound sb hf a)).symm.trans
      (by rw [same]; exact readPos _ ab)
  · intro same
    unfold position code
    exact congrArg (· / scale r B) (sum_congr rfl fun a ha => by rw [same a ha])

def readPositive (B : ℕ) (S K : Fin r → ℕ) (A : Fin r × Fin r → ℕ) (value : ℕ) : ℕ :=
  normalizeLayer B S K value / 2^code (classMarker r B) A % 2^scale r B

/-- For fixed totals and populations one recovered loss layer supplies every
cell. The query is independent of the matrix A. -/
theorem readPositive_eq (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B) (kb : ∀ i, K i ≤ B)
    (ab : ∀ a ∈ triangle (Fin r), A a ≤ B^2) :
    readPositive B S K A
        (Capped.layerCount (volume (classMarker r B) S) (∑ i, K i) (period r B) (requestedLoss B K)) =
      positiveCell S K A := by
  have digit := read_digit (positiveTuples S K) (fun f => position B (entry f))
    (fun f => ∏ i, M (S i) (f i)) (positive_mass_lt hr hB sb K) (position B A)
  simp only [← pow_mul, position_eq hr hB] at digit
  rw [readPositive, normalizeLayer_eq hr hB sb kb, digit, positiveCell]
  exact sum_congr (filter_congr fun _ hf => position_iff hr hB sb ab hf) fun _ _ => rfl

end GraphCounting.Wilf.Markers.ClassPairs
