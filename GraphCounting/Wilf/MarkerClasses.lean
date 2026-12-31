module

public import GraphCounting.Wilf.MarkerWeights

/-! # Cycle types grouped by label

Each class has a prescribed total and number of parts. Removing
singletons in §4.3 leaves ordinary derangement types in each class.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Equiv

variable {ι : Type} [Fintype ι]

/-- Population of the single marked cycle type. -/
def volume (q S : ι → ℕ) : ℕ := ∑ i, q i * S i

/-- The possible cycle types of a derangement with c cycles. -/
noncomputable def types (v c : ℕ) : Finset (Multiset ℕ) :=
  (fibre v v c).image Perm.cycleType

theorem mem_types {s : Multiset ℕ} {v c : ℕ} :
    s ∈ types v c ↔ s.sum = v ∧ s.card = c ∧ ∀ y ∈ s, 2 ≤ y := by
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := mem_image.mp h
    have shape := mem_fibre.mp hσ
    exact ⟨shape.1, shape.2, fun _ => Perm.two_le_of_mem_cycleType⟩
  · rintro ⟨hs, hc, hl⟩
    have pos : 0 < classSize v s := by
      have h := classSize_mul v s
      rw [ite_eq_left ⟨hs.le, hl⟩] at h
      exact Nat.pos_of_ne_zero fun hz => by
        rw [hz, zero_mul] at h
        exact (Nat.factorial_pos v).ne' h.symm
    obtain ⟨σ, hσ⟩ := card_pos.mp pos
    have eq := (mem_filter.mp hσ).2
    exact mem_image.mpr ⟨σ, mem_fibre.mpr (eq.symm ▸ And.intro hs hc), eq⟩

/-- Independently chosen cycle types, one for each class. -/
noncomputable def tuples (S K : ι → ℕ) : Finset (ι → Multiset ℕ) := by
  classical
  exact Fintype.piFinset fun i => types (S i) (K i)

theorem mem_tuples {S K : ι → ℕ} {f : ι → Multiset ℕ} :
    f ∈ tuples S K ↔ ∀ i, (f i).sum = S i ∧ (f i).card = K i ∧ ∀ x ∈ f i, 2 ≤ x := by
  classical
  simp only [tuples, Fintype.mem_piFinset, mem_types]

theorem tuple_mass {S K : ι → ℕ} {f : ι → Multiset ℕ} (hf : f ∈ tuples S K) :
    (∏ i, classSize (S i) (f i)) * (∏ i, z (f i)) = ∏ i, (S i).factorial := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨hs, _, hl⟩ := mem_tuples.mp hf i
  have eq := classSize_mul (S i) (f i)
  rw [ite_eq_left ⟨hs.le, hl⟩, hs] at eq
  simpa using eq

/-- Integer exponent recording the upper triangle of the gcd statistics. -/
def exponent [LinearOrder ι] (q : ι → ℕ) (f : ι → Multiset ℕ) : ℕ :=
  (∑ i, q i * G (f i)) + ∑ i, ∑ j with i < j, (q i).gcd (q j) * cross (f i) (f j)

end GraphCounting.Wilf.Markers
