module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Reading a rectangular array in two bases

Each column fits in a single base-q digit. Within that digit an ordinary
base-p expansion gives the entries, even if every entry is p − 1.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset

variable {p q r n : ℕ}

/-- First read the q-digit at j, then its p-digit at i. -/
def read (p q n i j : ℕ) : ℕ := (n / q ^ j % q) / p ^ i % p

private def digitsValue (p : ℕ) (d : Fin n → ℕ) : ℕ := ∑ i, d i * p ^ i.val

private theorem digitsValue_succ (p : ℕ) (d : Fin (n+1) → ℕ) :
    digitsValue p d = d 0 + p * digitsValue p (fun i : Fin n => d i.succ) := by
  rw [digitsValue, Fin.sum_univ_succ, digitsValue, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  exact congrArg (d 0 + ·) (sum_congr rfl fun i _ => Nat.mul_left_comm _ _ _)

/-- A string of n digits in base p has value strictly smaller than p^n. -/
private theorem digitsValue_lt (d : Fin n → ℕ) (bound : ∀ i, d i < p) :
    digitsValue p d < p ^ n := by
  induction n with
  | zero => simp [digitsValue]
  | succ n ih =>
    let tail (i : Fin n) := d i.succ
    have next : digitsValue p tail + 1 ≤ p ^ n := ih tail (fun i => bound i.succ)
    rw [digitsValue_succ, pow_succ']
    calc
      _ < p + p * digitsValue p tail := Nat.add_lt_add_right (bound 0) _
      _ = p * (digitsValue p tail + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ next

private theorem read_digitsValue (d : Fin n → ℕ) (bound : ∀ i, d i < p) (i : Fin n) :
    digitsValue p d / p ^ i.val % p = d i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [digitsValue_succ]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (bound 0)]
    | succ i =>
      have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (bound 0)
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp,
          Nat.div_eq_of_lt (bound 0), Nat.zero_add]
      exact ih (fun j => d j.succ) (fun j => bound j.succ) i

/-- Lemma 4.1. The entrywise bound suffices. The second base need only
exceed the size of a full column in the first base. -/
theorem read_two_bases (c : Fin (r+1) → Fin (r+1) → ℕ)
    (bound : ∀ a b, c a b < p) (space : p ^ (r+1) < q)
    (i j : Fin (r+1)) :
    read p q (∑ a, ∑ b, c a b * p ^ a.val * q ^ b.val) i.val j.val = c i j := by
  let column (b : Fin (r+1)) := digitsValue p (fun a => c a b)
  have fits (b) : column b < q :=
    (digitsValue_lt (fun a => c a b) (fun a => bound a b)).trans space
  have packed : (∑ a, ∑ b, c a b * p ^ a.val * q ^ b.val) = digitsValue q column := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
  rw [read, packed, read_digitsValue column fits j]
  exact read_digitsValue (fun a => c a j) (fun a => bound a j) i

/-- Equality of encodings forces the two full arrays to agree. -/
theorem two_bases_unique {c d : Fin (r+1) → Fin (r+1) → ℕ}
    (hc : ∀ a b, c a b < p) (hd : ∀ a b, d a b < p) (space : p ^ (r+1) < q)
    (same : (∑ a, ∑ b, c a b * p ^ a.val * q ^ b.val) =
            ∑ a, ∑ b, d a b * p ^ a.val * q ^ b.val) : c = d := by
  funext i j
  rw [← read_two_bases c hc space i j, same, read_two_bases d hd space i j]

/-- A list of contributions may visit the same position several times.
Collect the terms at each address before applying Lemma 4.1. -/
theorem read_square {α : Type} (s : Finset α) (a b c : α → ℕ)
    (loc : ∀ x ∈ s, a x ≤ r ∧ b x ≤ r)
    (small : ∀ i j, (∑ x ∈ s with (a x, b x) = (i,j), c x) < p)
    (space : p ^ (r+1) < q) {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) :
    read p q (∑ x ∈ s, q ^ b x * (p ^ a x * c x)) i j =
      ∑ x ∈ s with (a x, b x) = (i,j), c x := by
  let cell (i j : Fin (r+1)) := ∑ x ∈ s with (a x, b x) = (i.val,j.val), c x
  have collect : (∑ i, ∑ j, cell i j * p^i.val * q^j.val) =
      ∑ x ∈ s, q ^ b x * (p ^ a x * c x) := by
    simp only [cell, sum_mul, sum_filter]
    simp_rw [sum_comm (t := s)]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨ha,hb⟩ := loc x hx
    rw [sum_eq_single (⟨a x, by omega⟩ : Fin (r+1))]
    · rw [sum_eq_single (⟨b x, by omega⟩ : Fin (r+1))]
      · simp; ring
      · intro j _ ne
        simp [show b x ≠ j.val from fun eq => ne (Fin.ext eq.symm)]
      · simp
    · intro i _ ne
      simp [show a x ≠ i.val from fun eq => ne (Fin.ext eq.symm)]
    · simp
  rw [← collect]
  exact read_two_bases cell (fun _ _ => small _ _) space ⟨i,by omega⟩ ⟨j,by omega⟩

end GraphCounting.Wilf.Markers.ClassPairs
