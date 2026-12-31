module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # Cycle types and inserting fixed points

Mathlib's cycle type lists only nontrivial cycles. A permutation with
support of size v has the same nontrivial type as a derangement on v
letters. The binomial coefficient below accounts for the choice of support.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Finset Equiv

/-- The order of the centralizer on the moving vertices. -/
def z (m : Multiset ℕ) : ℕ :=
  m.prod * ∏ j ∈ m.toFinset, (m.count j).factorial

/-- The cardinality of the fibre over a nontrivial cycle type. -/
noncomputable def classSize (n : ℕ) (m : Multiset ℕ) : ℕ :=
  #{σ : Perm (Fin n) | σ.cycleType = m}

theorem classSize_mul (n : ℕ) (m : Multiset ℕ) :
    classSize n m * ((n - m.sum).factorial * z m) =
      if m.sum ≤ n ∧ ∀ x ∈ m, 2 ≤ x then n.factorial else 0 := by
  simpa only [classSize, z, Fintype.card_fin, Nat.mul_assoc] using
    Perm.card_of_cycleType_mul_eq (Fin n) m

theorem z_pos {m : Multiset ℕ} (hm : ∀ x ∈ m, 2 ≤ x) : 0 < z m :=
  Nat.mul_pos (Multiset.prod_pos fun x hx => by have := hm x hx; omega)
    (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

theorem classSize_extend (n : ℕ) (m : Multiset ℕ) :
    classSize n m = n.choose m.sum * classSize m.sum m := by
  by_cases hv : m.sum ≤ n
  · by_cases hm : ∀ x ∈ m, 2 ≤ x
    · have eq : classSize m.sum m * z m = m.sum.factorial := by
        have h := classSize_mul m.sum m
        rw [ite_eq_left ⟨le_rfl, hm⟩] at h
        simpa using h
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos (n - m.sum)) (z_pos hm))
      calc
        _ = n.factorial := by rw [classSize_mul, ite_eq_left ⟨hv, hm⟩]
        _ = n.choose m.sum * (classSize m.sum m * z m) * (n - m.sum).factorial := by
          rw [eq, Nat.choose_mul_factorial_mul_factorial hv]
        _ = _ := by ring
    · have empty (l : ℕ) : classSize l m = 0 :=
        (Perm.card_of_cycleType_eq_zero_iff (Fin l)).mpr fun h => hm h.2
      simp [empty]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hv), zero_mul]
    exact (Perm.card_of_cycleType_eq_zero_iff (Fin n)).mpr
      fun h => hv (by simpa using h.1)

/-- All permutations on n letters with v moving letters and c nontrivial cycles. -/
noncomputable def fibre (n v c : ℕ) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => σ.cycleType.sum = v ∧ σ.cycleType.card = c

@[simp] theorem mem_fibre {n v c : ℕ} {σ : Perm (Fin n)} :
    σ ∈ fibre n v c ↔ σ.cycleType.sum = v ∧ σ.cycleType.card = c := by
  simp [fibre]

/-- The same set of possible types can serve for two different ambient sizes. -/
theorem sum_classes (n v c : ℕ) (F : Multiset ℕ → ℕ)
    (T : Finset (Multiset ℕ)) (covers : ∀ σ ∈ fibre n v c, σ.cycleType ∈ T)
    (shape : ∀ m ∈ T, m.sum = v ∧ m.card = c) :
    ∑ σ ∈ fibre n v c, F σ.cycleType = ∑ m ∈ T, classSize n m * F m := by
  rw [← sum_fiberwise_of_maps_to' (g := Perm.cycleType) covers F]
  refine sum_congr rfl fun m hm => ?_
  have eq : {σ ∈ fibre n v c | σ.cycleType = m} =
      (univ.filter fun σ : Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [mem_filter, mem_fibre, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ shape m hm
  rw [eq, sum_const, smul_eq_mul]
  rfl

theorem fibre_sum (n v c : ℕ) (F : Multiset ℕ → ℕ) :
    ∑ σ ∈ fibre n v c, F σ.cycleType =
      n.choose v * ∑ σ ∈ fibre v v c, F σ.cycleType := by
  let T := (fibre n v c).image Perm.cycleType ∪ (fibre v v c).image Perm.cycleType
  have shape : ∀ m ∈ T, m.sum = v ∧ m.card = c := by
    intro m hm
    rcases mem_union.mp hm with h | h
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
      exact mem_fibre.mp hσ
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
      exact mem_fibre.mp hσ
  rw [sum_classes n v c F T (fun σ h => mem_union_left _ (mem_image_of_mem _ h)) shape,
    sum_classes v v c F T (fun σ h => mem_union_right _ (mem_image_of_mem _ h)) shape,
    mul_sum]
  exact sum_congr rfl fun m hm => by
    rw [classSize_extend n m, (shape m hm).1, Nat.mul_assoc]

end GraphCounting.Wilf
