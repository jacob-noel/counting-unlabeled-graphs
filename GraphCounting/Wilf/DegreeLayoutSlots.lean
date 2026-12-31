module

public import GraphCounting.Wilf.DegreeLayoutParams
import Mathlib.Data.Nat.ModEq

/-! # A concrete supply of singleton columns

Choose the last g slots of the first row and the first g slots in every
later row. Every chosen offset lies in [a*q−T,T). No other offset in
the block can have the same residue modulo T.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout

variable {T a g : ℕ}

def slot (q : ℕ) (i : Fin a) (j : Fin g) :=
  if i.val = 0 then q-g+j.val else j.val

def offset (q : ℕ) (i : Fin a) (j : Fin g) := i.val*q + slot q i j

theorem slot_lt {q : ℕ} (fit : g ≤ q) (i : Fin a) (j : Fin g) : slot q i j < q := by
  unfold slot
  split <;> omega

theorem window {q : ℕ} (fit : g ≤ q) (bound : q ≤ T) (room : (a-1)*q+g ≤ T) (i : Fin a) (j : Fin g) :
    a*q ≤ T + offset q i j ∧ offset q i j < T := by
  have pos := Nat.zero_lt_of_lt i.isLt
  have eq : a*q = (a-1)*q + q := by
    rw [← Nat.succ_mul, show (a-1).succ = a by omega]
  have endRow := Nat.mul_le_mul_right q (show i.val ≤ a-1 by omega)
  unfold offset slot
  split
  next h => rw [h,zero_mul]; omega
  next h =>
    have start := Nat.mul_le_mul_right q (show 1 ≤ i.val by omega)
    rw [one_mul] at start
    omega

def selected (pos : 0 < T) (start q : ℕ) (i : Fin a) (j : Fin g) : Fin T :=
  ⟨(start + offset q i j)%T, Nat.mod_lt _ pos⟩

theorem selected_injective (pos : 0 < T) (start : ℕ) {q : ℕ}
    (fit : g ≤ q) (bound : q ≤ T) (room : (a-1)*q+g ≤ T) (i : Fin a) :
    Function.Injective (selected pos start q i (g := g)) := by
  intro j l h
  have eq : offset q i j ≡ offset q i l [MOD T] :=
    Nat.ModEq.add_left_cancel' start (congrArg Fin.val h)
  have same := eq.eq_of_lt_of_lt (window fit bound room i j).2 (window fit bound room i l).2
  apply Fin.ext
  unfold offset slot at same
  split at same <;> omega

/-- The selected label occurs exactly once in the block, in row i. -/
theorem singleton (pos : 0 < T) (start : ℕ) {q : ℕ}
    (fit : g ≤ q) (bound : q ≤ T) (room : (a-1)*q+g ≤ T) (i : Fin a) (j : Fin g) (r : Fin a) :
    marked (start+r.val*q) q (selected pos start q i j) ↔ r = i := by
  constructor
  · rintro ⟨l,eq⟩
    rw [add_assoc] at eq
    have mod : r.val*q + l.val ≡ offset q i j [MOD T] :=
      Nat.ModEq.add_left_cancel' start eq
    have small : r.val*q + l.val < a*q := by
      have h := Nat.mul_le_mul_right q r.isLt
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨lo,hi⟩ := window fit bound room i j
    have same := le_antisymm (mod.le_of_lt_add (by omega)) (mod.symm.le_of_lt_add (by omega))
    have h := congrArg (· / q) same
    have positive := Nat.zero_lt_of_lt l.isLt
    unfold offset at h
    rw [Nat.mul_comm r.val, Nat.mul_comm i.val, Nat.mul_add_div positive,
      Nat.mul_add_div positive, Nat.div_eq_of_lt l.isLt, Nat.div_eq_of_lt (slot_lt fit i j)] at h
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨⟨slot q r j,slot_lt fit r j⟩,by rw [add_assoc]; rfl⟩

end GraphCounting.Wilf.Degrees.Layout
