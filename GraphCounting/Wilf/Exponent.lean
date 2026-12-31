module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Pair-orbit exponents for an arbitrary multiset of cycle lengths. -/

@[expose] public section

namespace GraphCounting.Wilf

/-- Contribution of one new cycle against all previously listed cycles. -/
def gcdSum (a : ℕ) (s : Multiset ℕ) : ℕ := (s.map (Nat.gcd a)).sum

/-- All ordered pairs of cycles, including the diagonal. -/
def orderedSum (s : Multiset ℕ) : ℕ := (s.map (fun a => gcdSum a s)).sum

/-- The exponent from distinct cycles. Remove the diagonal before halving. -/
def G (s : Multiset ℕ) : ℕ := (orderedSum s - s.sum) / 2

/-- The exponent from unordered pairs inside one cycle. -/
def H (s : Multiset ℕ) : ℕ := (s.map (fun a => a / 2)).sum

/-- The full exponent in Burnside's formula on these cycles. -/
def E (s : Multiset ℕ) : ℕ := G s + H s

@[simp] theorem gcdSum_zero (a : ℕ) : gcdSum a 0 = 0 := by simp [gcdSum]

@[simp] theorem gcdSum_cons (a b : ℕ) (s : Multiset ℕ) :
    gcdSum a (b ::ₘ s) = a.gcd b + gcdSum a s := by simp [gcdSum]

theorem orderedSum_cons (a : ℕ) (s : Multiset ℕ) :
    orderedSum (a ::ₘ s) = a + 2 * gcdSum a s + orderedSum s := by
  -- The new row and column agree by symmetry of gcd.
  have row (b : ℕ) : gcdSum b (a ::ₘ s) = a.gcd b + gcdSum b s := by
    rw [gcdSum_cons, Nat.gcd_comm]
  unfold orderedSum
  rw [Multiset.map_cons, Multiset.sum_cons, gcdSum_cons, Nat.gcd_self]
  simp only [row, Multiset.sum_map_add, two_mul, add_assoc]
  rfl

theorem orderedSum_eq (s : Multiset ℕ) : orderedSum s = s.sum + 2 * G s := by
  induction s using Multiset.induction_on with
  | empty => simp [G, orderedSum]
  | cons a s ih =>
    unfold G at *
    rw [orderedSum_cons, Multiset.sum_cons]
    omega

@[simp] theorem G_zero : G 0 = 0 := by simp [G, orderedSum]

theorem G_cons (a : ℕ) (s : Multiset ℕ) : G (a ::ₘ s) = G s + gcdSum a s := by
  have h := orderedSum_eq (a ::ₘ s)
  rw [orderedSum_cons, orderedSum_eq s, Multiset.sum_cons] at h
  omega

@[simp] theorem H_zero : H 0 = 0 := by simp [H]

theorem H_cons (a : ℕ) (s : Multiset ℕ) : H (a ::ₘ s) = H s + a / 2 := by
  simp [H, add_comm]

@[simp] theorem E_zero : E 0 = 0 := by simp [E]

theorem E_cons (a : ℕ) (s : Multiset ℕ) :
    E (a ::ₘ s) = E s + a / 2 + gcdSum a s := by
  rw [E, G_cons, H_cons, E]
  omega

end GraphCounting.Wilf
