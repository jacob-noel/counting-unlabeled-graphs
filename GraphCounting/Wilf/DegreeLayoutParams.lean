module

public import GraphCounting.Wilf.DegreeLayout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite conditions on the prescribed rows

The last vertex has degree d and contributes one edge to each initial
row exactly when its degree is high. Here q and e denote the remaining
lengths of an initial row and of the last row.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout

def delta (n d : ℕ) := if (n-1)/2 < d then 1 else 0
def q (n k d : ℕ) := k - delta n d
def e (n s d : ℕ) := d - s * delta n d
def used (n s k d : ℕ) := s * q n k d + e n s d

def beta (n s T k d : ℕ) : Reflection.Profile T := target k (used n s k d)

structure Params (n s T a k d : ℕ) : Prop where
  size : n = s+T+1
  large : 2 ≤ k
  height : 2 ≤ a
  multiple : a ∣ s
  small : 4*s ≤ n-1
  mid : 2*k ≤ n-1
  strip : 2*((a-1)*k) ≤ n-1
  last : d < n
  low : d ≤ (n-1)/2 → d ≤ k
  parity : Even ((n-1)*k+d)

namespace Params

variable {n s T a k d : ℕ} (p : Params n s T a k d)

include p

theorem rows : 3*s ≤ T := by have := p.size; have := p.small; omega

theorem room : k < T := by
  have := p.size
  have := p.mid
  have := p.large
  have := p.rows
  omega

theorem positive : 0 < T := Nat.zero_lt_of_lt p.room

theorem q_eq : q n k d + delta n d = k := by
  have := p.large
  unfold q delta
  split <;> omega

theorem e_eq : e n s d + s * delta n d = d := by
  have := p.small
  unfold e delta
  split <;> simp only [mul_one,mul_zero] <;> omega

theorem q_fit : q n k d ≤ T := (Nat.sub_le _ _).trans p.room.le

theorem e_fit : e n s d ≤ T := by
  unfold e delta
  split
  next =>
    have := p.size
    have := p.last
    rw [mul_one]
    omega
  next low =>
    rw [mul_zero,Nat.sub_zero]
    exact (p.low (by omega)).trans p.room.le

theorem supply : k/2 ≤ q n k d ∧ (a-1)*q n k d + k/2 ≤ T := by
  have := p.large
  have := p.rows
  have := p.size
  have := p.mid
  have := p.strip
  have h := Nat.mul_le_mul_left (a-1) (show q n k d ≤ k from Nat.sub_le _ _)
  constructor
  · unfold q delta; split <;> omega
  · omega

theorem fits : used n s k d ≤ T*k := by
  have hq := Nat.mul_le_mul_left s (show q n k d ≤ k from Nat.sub_le _ _)
  have h₁ := Nat.mul_le_mul_right k p.rows
  have h₂ := Nat.mul_le_mul_left T p.large
  unfold used
  nlinarith [p.e_fit]

theorem load_bound (i : Fin T) : load (used n s k d) i ≤ (s*k+n)/T+1 := by
  have hq := Nat.mul_le_mul_left s (show q n k d ≤ k from Nat.sub_le _ _)
  have he := p.e_fit
  have := p.size
  have h : used n s k d / T ≤ (s*k+n)/T := Nat.div_le_div_right (by unfold used; omega)
  rw [load_eq]
  split <;> omega

theorem beta_lt (i : Fin T) : beta n s T k d i < T :=
  (Nat.sub_le _ _).trans_lt p.room

/-- Removing the prescribed edges changes the degree sum by twice their
number, including the edges joining initial vertices to the last vertex. -/
theorem balance :
    (∑ i, beta n s T k d i) + 2 * (s*k + e n s d) = (n-1)*k+d := by
  have h := target_total _ p.positive p.fits
  have hq := congrArg (s * ·) p.q_eq
  rw [Nat.mul_add] at hq
  rw [show n-1 = s+T by have := p.size; omega, Nat.add_mul]
  unfold beta
  unfold used at h ⊢
  have := p.e_eq
  omega

theorem even : ∃ m, (∑ i, beta n s T k d i) = 2*m := by
  obtain ⟨r,h⟩ := p.parity
  have := p.balance
  exact ⟨r - (s*k + e n s d),by omega⟩

end Params

end GraphCounting.Wilf.Degrees.Layout
