module

public import GraphCounting.Wilf.Membership.BurnsideData

/-! # Burnside's sum grouped by full cycle type -/

@[expose] public section

namespace GraphCounting.Wilf.Membership

open Finset Equiv

variable {n : ℕ} {s : Multiset ℕ}

theorem sum_fullType {β : Type} [AddCommMonoid β] (n : ℕ) (f : Multiset ℕ → β) :
    ∑ σ : Perm (Fin n), f (fullType σ) = ∑ s ∈ partitions n, M n s • f s := by
  have covers : ∀ σ ∈ (univ : Finset (Perm (Fin n))), fullType σ ∈ partitions n :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to' covers f]
  exact sum_congr rfl fun s hs => by rw [sum_const, card_fullType hs]

/-- Group the ordinary Burnside sum by full cycle type. -/
theorem burnside_partitions (n : ℕ) :
    n.factorial * u n = ∑ s ∈ partitions n, M n s * fixedGraphs s := by
  rw [burnside_pairOrbits]
  simp only [pairOrbits_fullType]
  simpa only [smul_eq_mul, fixedGraphs] using sum_fullType n fixedGraphs

theorem identity_mem (n : ℕ) : Multiset.replicate n 1 ∈ partitions n := by
  refine mem_partitions.mpr ⟨by simp, fun x hx => ?_⟩
  rw [(Multiset.mem_replicate.mp hx).2]
  exact Nat.one_pos

theorem A_identity (n : ℕ) : A (Multiset.replicate n 1) = 2 ^ n.choose 2 / n.factorial := by
  have he : E (Multiset.replicate n 1) = n.choose 2 := by
    simpa using E_fixed 0 n
  have hz : z (Multiset.replicate n 1) = n.factorial := by
    simpa [Padding.pad, show z 0 = 1 by simp [z]] using
      Padding.z_pad n (show 1 ∉ (0 : Multiset ℕ) by simp)
  rw [A, fixedGraphs, he, hz]

/-- Cancel the order of the symmetric group in each conjugacy class. -/
theorem burnside_rational (n : ℕ) :
    (u n : ℚ) = ∑ s ∈ partitions n, (fixedGraphs s : ℚ) / z s := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℚ) ≠ 0)
  rw [← Nat.cast_mul, burnside_partitions, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hz : (z s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul ((M_mul_z hs).symm ▸ n.factorial_ne_zero))
  rw [Nat.cast_mul, ← M_mul_z hs, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hz]

end GraphCounting.Wilf.Membership
