module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Division by local carries

Section 8.1. Each wire is counted at its head and at its tail. Input and
output edges have just one endpoint. The projection is required to preserve
addition and one, so it may include coefficient extraction.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision

open Finset

/-- A finite network as in Lemma 8.1. Parallel wires are separate indices.
Input values are natural numbers cast into the ring. All outputs have value zero. -/
structure Network where
  L : ℕ
  positive : 0 < L
  A : Type
  [ring : CommRing A]
  project : A →+ ZMod L
  one : project 1 = 1
  Input : Type
  Node : Type
  Wire : Type
  Output : Type
  [inputs : Fintype Input]
  [nodes : Fintype Node]
  [wires : Fintype Wire]
  [outputs : Fintype Output]
  [nodeEq : DecidableEq Node]
  weight : Input → ℕ
  value : Wire → A
  enter : Input → Node
  head : Wire → Node
  tail : Wire → Node
  leave : Output → Node
  balance : ∀ v, (∑ i with enter i = v, (weight i : A)) +
    (∑ e with head e = v, value e) =
    (∑ e with tail e = v, value e) + ∑ j with leave j = v, (0 : A)

attribute [instance] Network.ring Network.inputs Network.nodes Network.wires Network.outputs
  Network.nodeEq

namespace Network

variable (G : Network)

instance : NeZero G.L := ⟨G.positive.ne'⟩

def remainder (a : G.A) : ℤ := (G.project a).val

theorem remainder_cast (a : G.A) : (G.remainder a : ZMod G.L) = G.project a := by
  rw [remainder, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem remainder_nat (w : ℕ) : G.remainder w = (↑(w % G.L) : ℤ) := by
  have proj : G.project (w : G.A) = (w : ZMod G.L) := by
    induction w with
    | zero => simp
    | succ w ih => rw [Nat.cast_succ, map_add, ih, G.one, Nat.cast_succ]
  rw [remainder, proj, ZMod.val_natCast]

/-- The signed excess of the incoming representatives. -/
def excess (v : G.Node) : ℤ :=
  (∑ i with G.enter i = v, G.remainder (G.weight i)) +
  (∑ e with G.head e = v, G.remainder (G.value e)) -
  (∑ e with G.tail e = v, G.remainder (G.value e))

def carry (v : G.Node) : ℤ := G.excess v / G.L

/-- Exactness is local, even at a node that splits zero. -/
theorem mul_carry (v : G.Node) : (G.L : ℤ) * G.carry v = G.excess v := by
  apply Int.mul_ediv_cancel'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h := congrArg G.project (G.balance v)
  simp only [map_add, map_sum, sum_const_zero, add_zero] at h
  simp only [excess, Int.cast_sub, Int.cast_add, Int.cast_sum, remainder_cast, h, sub_self]

/-- Bound the two sides separately. This also handles loops, which appear
on both sides of the balance equation. -/
def indegree (v : G.Node) : ℕ :=
  #{i | G.enter i = v} + #{e | G.head e = v}

def outdegree (v : G.Node) : ℕ :=
  #{e | G.tail e = v} + #{j | G.leave j = v}

private theorem remainder_sum {α : Type} (s : Finset α) (f : α → G.A) :
    0 ≤ ∑ a ∈ s, G.remainder (f a) ∧
    ∑ a ∈ s, G.remainder (f a) ≤ (G.L : ℤ) * s.card := by
  constructor
  · exact sum_nonneg fun _ _ => Int.natCast_nonneg _
  · calc
      _ ≤ ∑ _a ∈ s, (G.L : ℤ) := by
        apply sum_le_sum
        intro a _
        exact Int.ofNat_le.mpr (ZMod.val_lt _).le
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem carry_bounds (v : G.Node) :
    -(G.outdegree v : ℤ) ≤ G.carry v ∧ G.carry v ≤ G.indegree v := by
  have hi := G.remainder_sum {i | G.enter i = v} fun i => G.weight i
  have hh := G.remainder_sum {e | G.head e = v} G.value
  have ht := G.remainder_sum {e | G.tail e = v} G.value
  have pos : 0 < (G.L : ℤ) := Int.ofNat_lt.mpr G.positive
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_carry, outdegree, Nat.cast_add, mul_neg, mul_add, excess]
    have : 0 ≤ (G.L : ℤ) * (#{j | G.leave j = v} : ℤ) :=
      mul_nonneg pos.le (Int.natCast_nonneg _)
    omega
  · apply le_of_mul_le_mul_left _ pos
    rw [mul_carry, indegree, Nat.cast_add, mul_add, excess]
    omega

theorem carry_bound (v : G.Node) :
    (G.carry v).natAbs ≤ max (G.indegree v) (G.outdegree v) := by
  have := G.carry_bounds v
  omega

/-- Each internal wire appears once with each sign. -/
theorem sum_excess : ∑ v, G.excess v = ∑ i, (↑(G.weight i % G.L) : ℤ) := by
  unfold excess
  rw [sum_sub_distrib, sum_add_distrib,
    sum_fiberwise_of_maps_to (g := G.enter) (fun _ _ => mem_univ _),
    sum_fiberwise_of_maps_to (g := G.head) (fun _ _ => mem_univ _),
    sum_fiberwise_of_maps_to (g := G.tail) (fun _ _ => mem_univ _), add_sub_cancel_right]
  exact sum_congr rfl fun _ _ => G.remainder_nat _

/-- Lemma 8.1, equation (8.2), with the quotient specified in ℤ. -/
theorem local_division_int {R : ℤ} (total : ∑ i, (G.weight i : ℤ) = G.L * R) :
    R = (∑ i, (↑(G.weight i / G.L) : ℤ)) + ∑ v, G.carry v := by
  apply mul_left_cancel₀ (show (G.L : ℤ) ≠ 0 from (Int.ofNat_lt.mpr G.positive).ne')
  rw [mul_add, mul_sum, mul_sum]
  simp_rw [G.mul_carry]
  rw [G.sum_excess, add_comm, ← sum_add_distrib, ← total]
  apply sum_congr rfl
  intro i _
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The form used when the quotient counts a finite set. -/
theorem local_division {R : ℕ} (total : ∑ i, G.weight i = G.L * R) :
    (R : ℤ) = (∑ i, (↑(G.weight i / G.L) : ℤ)) + ∑ v, G.carry v :=
  G.local_division_int (by exact_mod_cast total)

/-- The two finite sets used by the verifier in §8.2. -/
abbrev Position := Σ i : G.Input, Fin (G.weight i / G.L)

abbrev Copy := Σ v : G.Node, Fin (G.carry v).natAbs

def sign (c : G.Copy) : ℤ := (G.carry c.1).sign

theorem sum_sign : ∑ c : G.Copy, G.sign c = ∑ v, G.carry v := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simp only [sign, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, Int.sign_mul_natAbs]

theorem count_positions {R : ℕ} (total : ∑ i, G.weight i = G.L * R) :
    (R : ℤ) = Fintype.card G.Position + ∑ c : G.Copy, G.sign c := by
  unfold Position
  rw [sum_sign, Fintype.card_sigma]
  simpa only [Fintype.card_fin, Nat.cast_sum] using G.local_division total

end Network

end GraphCounting.Wilf.LocalDivision
