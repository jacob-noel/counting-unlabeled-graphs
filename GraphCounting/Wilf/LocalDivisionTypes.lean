module

public import GraphCounting.Wilf.ColoringSum
import GraphCounting.Wilf.MarkerWeights
import Mathlib.Tactic.Ring

/-! # The cycle table in Lemma 10.1

Choose the cycle through the least remaining label. At a fixed type the
fraction of labels in cycles of length r is r times its multiplicity
divided by the total size. Clearing denominators gives the recurrence
over the naturals, before casting into the coefficient ring.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Types

open Finset Padding Coloring
open GraphCounting.Wilf.Membership (M M_mul_z partitions mem_partitions)

variable {j t r : ℕ} {s : Multiset ℕ} {A : Type} [CommRing A]

/-- Types on t remaining labels with no cycles of length at most j. -/
def tails (j t : ℕ) := (partitions t).filter fun s => ∀ r ∈ s, j < r

theorem mem_tails : s ∈ tails j t ↔ s.sum = t ∧ ∀ r ∈ s, j < r := by
  simp only [tails, mem_filter, mem_partitions]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
    ⟨⟨h.1,fun x hx => Nat.zero_lt_of_lt (h.2 x hx)⟩,h.2⟩⟩

private theorem erase_mem (h : s ∈ tails j t) (hr : r ∈ s) :
    s.erase r ∈ tails j (t-r) := by
  obtain ⟨size,gt⟩ := mem_tails.mp h
  rw [← Multiset.cons_erase hr, Multiset.sum_cons] at size
  exact mem_tails.mpr ⟨by omega,fun x hx => gt x (Multiset.erase_subset r s hx)⟩

private theorem cons_mem (hr : r ∈ Ioc j t) (h : s ∈ tails j (t-r)) :
    r ::ₘ s ∈ tails j t := by
  obtain ⟨gt,le⟩ := mem_Ioc.mp hr
  obtain ⟨size,large⟩ := mem_tails.mp h
  refine mem_tails.mpr ⟨by rw [Multiset.sum_cons, size, Nat.add_sub_of_le le], ?_⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | h
  · exact gt
  · exact large x h

private theorem erase_z (hr : r ∈ s) : z s = z (s.erase r) * (s.count r * r) := by
  have hi := z_pad (s.count r) (notMem_core r s)
  rw [pad_core] at hi
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.count_pos.mpr hr).ne'
  have he := pad_core r s
  rw [hk, pad_succ] at he
  have herase : s.erase r = pad r k (core r s) :=
    (congrArg (fun u : Multiset ℕ => u.erase r) he.symm).trans
      (Multiset.erase_cons_head _ _)
  rw [herase, z_pad k (notMem_core r s), hi, hk, Nat.succ_eq_add_one, pow_succ, Nat.factorial_succ]
  ring

/-- Ordered companions of the least remaining label on its cycle. -/
def companions (t r : ℕ) := (t-1).factorial / (t-r).factorial

theorem companions_exact (hr : 0 < r) :
    companions t r * (t-r).factorial = (t-1).factorial :=
  Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))

/-- Partition a conjugacy class according to the length of the cycle
containing one specified label. -/
theorem split_class (ht : 0 < t) (h : s ∈ tails j t) :
    M t s = ∑ r ∈ Ioc j t with r ∈ s, companions t r * M (t-r) (s.erase r) := by
  obtain ⟨size,large⟩ := mem_tails.mp h
  have hz : 0 < z s := Nat.mul_pos
    (Multiset.prod_pos fun x hx => Nat.zero_lt_of_lt (large x hx))
    (prod_pos fun _ _ => Nat.factorial_pos _)
  have support : {r ∈ Ioc j t | r ∈ s} = s.toFinset := by
    ext r
    rw [mem_filter, Multiset.mem_toFinset]
    exact and_iff_right_of_imp fun hr =>
      mem_Ioc.mpr ⟨large r hr, (Multiset.le_sum_of_mem hr).trans_eq size⟩
  have term (r : ℕ) (hr : r ∈ s.toFinset) :
      companions t r * M (t-r) (s.erase r) * z s =
        (t-1).factorial * (s.count r * r) := by
    have hmem := Multiset.mem_toFinset.mp hr
    have htail := (mem_filter.mp (erase_mem h hmem)).1
    rw [erase_z hmem, ← mul_assoc, mul_assoc _ _ (z _), M_mul_z htail,
      companions_exact (Nat.zero_lt_of_lt (large r hmem))]
  have mass : ∑ r ∈ s.toFinset, s.count r * r = t := by
    have eq := sum_multiset_map_count s id
    rw [Multiset.map_id, size] at eq
    exact eq.symm
  apply Nat.eq_of_mul_eq_mul_right hz
  rw [M_mul_z (mem_filter.mp h).1, support, sum_mul, sum_congr rfl term, ← mul_sum,
    mass, mul_comm]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact Nat.factorial_succ u

variable (H : ℕ → A)

/-- The semantic value of U_j(t). -/
def U (j t : ℕ) := ∑ s ∈ tails j t, (M t s : A) * cycleProduct H s

theorem U_zero (j : ℕ) : U H j 0 = 1 := by
  have h : tails j 0 = {0} := by
    ext s
    rw [mem_tails, mem_singleton]
    constructor
    · rintro ⟨size,large⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro r hr
      have := large r hr
      have := Multiset.le_sum_of_mem hr
      omega
    · rintro rfl
      simp
  simp [U, h, M, cycleProduct, z]

/-- The increasing-order recurrence. All factorial divisions are already
exact in ℕ and no inversion is used in A. -/
theorem U_step (j : ℕ) (ht : 0 < t) :
    U H j t = ∑ r ∈ Ioc j t, (companions t r : A) * H r * U H j (t-r) := by
  let term (r : ℕ) (s : Multiset ℕ) :=
    (companions t r : A) * M (t-r) (s.erase r) * cycleProduct H s
  calc
    _ = ∑ s ∈ tails j t, ∑ r ∈ Ioc j t, if r ∈ s then term r s else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [split_class ht hs, Nat.cast_sum, sum_mul, ← sum_filter]
      simp only [term, Nat.cast_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter, U, mul_sum]
      refine sum_bij' (fun s _ => s.erase r) (fun s _ => r ::ₘ s)
        (fun _ h => erase_mem (mem_filter.mp h).1 (mem_filter.mp h).2)
        (fun _ h => mem_filter.mpr ⟨cons_mem hr h, Multiset.mem_cons_self _ _⟩)
        (fun _ h => Multiset.cons_erase (mem_filter.mp h).2)
        (fun _ _ => Multiset.erase_cons_head _ _) ?_
      intro s hs
      have he : cycleProduct H s = H r * cycleProduct H (s.erase r) := by
        convert (show cycleProduct H (r ::ₘ s.erase r) = H r * cycleProduct H (s.erase r)
          by simp [cycleProduct]) using 2
        exact (Multiset.cons_erase (mem_filter.mp hs).2).symm
      unfold term
      rw [he]
      ring

/-- Select the prescribed cycles on n labels, leaving t unused. -/
def prescribed (n t : ℕ) (p : Multiset ℕ) := n.factorial / (t.factorial * z p)

variable {n : ℕ} {p : Multiset ℕ}

theorem prescribed_exact (hp : ∀ x ∈ p, 0 < x) (size : p.sum + t = n) :
    prescribed n t p * (t.factorial * z p) = n.factorial := by
  have hm := M_mul_z (mem_partitions.mpr ⟨rfl,hp⟩)
  apply Nat.div_mul_cancel
  refine ⟨n.choose t * M p.sum p, ?_⟩
  subst n
  rw [← Nat.add_choose_mul_factorial_mul_factorial p.sum t, ← hm]
  ring

private theorem join_mem (hp : ∀ x ∈ p, 0 < x) (size : p.sum + t = n)
    (small : ∀ x ∈ p, x ≤ j) (tail : s ∈ tails j t) :
    p + s ∈ (partitions n).filter fun u => u.filter (· ≤ j) = p := by
  obtain ⟨mass,large⟩ := mem_tails.mp tail
  refine mem_filter.mpr ⟨mem_partitions.mpr ⟨by rw [Multiset.sum_add, mass, size],?_⟩,?_⟩
  · intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact hp x h
    · exact Nat.zero_lt_of_lt (large x h)
  · rw [Multiset.filter_add, Multiset.filter_eq_self.mpr small,
      Multiset.filter_eq_nil.mpr (fun x hx => not_le_of_gt (large x hx)), add_zero]

theorem split_tail (size : p.sum + t = n) (hs : s ∈ partitions n)
    (h : s.filter (· ≤ j) = p) :
    ∃ v ∈ tails j t, p + v = s := by
  have union := Multiset.filter_add_not (· ≤ j) s
  rw [h] at union
  refine ⟨_,mem_tails.mpr ⟨?_,?_⟩,union⟩
  · have total := (mem_partitions.mp hs).1
    rw [← union, Multiset.sum_add] at total
    exact Nat.add_left_cancel (total.trans size.symm)
  · exact fun _ hx => lt_of_not_ge (Multiset.mem_filter.mp hx).2

/-- The number of full permutations in a joined type factors over the
prefix and suffix. The division for the prefix takes place in ℕ. -/
theorem join_class (hp : ∀ x ∈ p, 0 < x) (size : p.sum + t = n)
    (small : ∀ x ∈ p, x ≤ j) (tail : s ∈ tails j t) :
    M n (p+s) = prescribed n t p * M t s := by
  have split : Disjoint p s := Multiset.disjoint_left.mpr fun {x} hx hy =>
    not_lt_of_ge (small x hx) ((mem_tails.mp tail).2 x hy)
  have mem := (mem_filter.mp (join_mem hp size small tail)).1
  have nonzero : 0 < z (p+s) := Nat.mul_pos
    (Multiset.prod_pos (mem_partitions.mp mem).2) (prod_pos fun _ _ => Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right nonzero
  rw [M_mul_z mem, Markers.z_add split, mul_mul_mul_comm,
    M_mul_z (mem_filter.mp tail).1, mul_assoc, mul_comm (z p), prescribed_exact hp size]

/-- The prefix formula of Lemma 10.1, including a zero value when the
prescribed cycles already need more than n labels. -/
theorem prefix_sum (n : ℕ) (hp : ∀ x ∈ p, 0 < x) (small : ∀ x ∈ p, x ≤ j) :
    (∑ s ∈ partitions n with s.filter (· ≤ j) = p, (M n s : A) * cycleProduct H s) =
      if p.sum ≤ n then
        (prescribed n (n-p.sum) p : A) * cycleProduct H p * U H j (n-p.sum)
      else 0 := by
  split
  next fit =>
    have size := Nat.add_sub_of_le fit
    rw [U, mul_sum]
    symm
    refine sum_bij (fun s _ => p+s) (fun _ h => join_mem hp size small h)
      (fun _ _ _ _ eq => add_left_cancel eq)
      (fun _ hs => by
        obtain ⟨v,hv,e⟩ := split_tail size (mem_filter.mp hs).1 (mem_filter.mp hs).2
        exact ⟨v,hv,e⟩) ?_
    intro s hs
    rw [join_class hp size small hs, Nat.cast_mul, mul_mul_mul_comm]
    simp only [cycleProduct, Multiset.map_add, Multiset.prod_add]
  next over =>
    apply sum_eq_zero
    intro s hs
    obtain ⟨mem,chosen⟩ := mem_filter.mp hs
    have union := Multiset.filter_add_not (· ≤ j) s
    have total := (mem_partitions.mp mem).1
    rw [chosen] at union
    rw [← union, Multiset.sum_add] at total
    omega

end GraphCounting.Wilf.LocalDivision.Types
