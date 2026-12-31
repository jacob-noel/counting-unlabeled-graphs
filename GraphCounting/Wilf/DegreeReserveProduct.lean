module

public import GraphCounting.Wilf.DegreeReserveGroups
public import GraphCounting.Wilf.InsertionStripInputs

/-! # The two factors of an identity pattern (§12.1)

Starting from a passing realization, the tests on cycles outside the
rows already hold. Every other test belongs to exactly one block.
Splitting the blocks therefore splits the set of passing realizations
as a Cartesian product.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion Insertion.Cost Insertion.Strip
open scoped Classical

variable {n a g T : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {S : Finset ℕ} {P : Pattern side a}

abbrev Passing (S : Finset ℕ) (P : Pattern side a) :=
  {f : Assignment P // ∀ c, cycleDegree (realize side a ⟨P,f⟩).val c ∈ sideSet n S (side c)}

def rowTest (S : Finset ℕ) (P : Pattern side a) (B : Block side a) (i : Fin a) (u : ℕ) :=
  degreeAt P (row B i) u ∈ sideSet n S (side (row B i))

abbrev Choice (S : Finset ℕ) (P : Pattern side a) (B : Block side a) :=
  {f : Stars P B → Fin a // ∀ i, rowTest S P B i (hits f i)}

abbrev Initial (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a)) :=
  ∀ B : I, Choice S P B.val

abbrev Later (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a)) :=
  ∀ B : {B // B ∉ I}, Choice S P B.val

theorem pass_rows (f : Passing S P) (B : Block side a) (i : Fin a) :
    rowTest S P B i (hits (f.val B) i) := by
  rw [rowTest, ← degree_row P f.val]
  exact f.property _

/-- The inverse uses any passing realization to check the fixed tests.
The assignments themselves use only the separate strip choices. -/
def byBlock (witness : Passing S P) : Passing S P ≃ (∀ B, Choice S P B) where
  toFun f B := ⟨f.val B, pass_rows f B⟩
  invFun choices := ⟨fun B => (choices B).val, by
    intro c
    obtain ⟨⟨B,i⟩ | z,rfl⟩ := (cycles side a).surjective c
    · change cycleDegree _ (row B i) ∈ sideSet n S (side (row B i))
      rw [degree_row]
      exact (choices B).property i
    · change cycleDegree _ z.val ∈ sideSet n S (side z.val)
      rw [degree_other P _ z, ← degree_other P witness.val z]
      exact witness.property _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def separate (witness : Passing S P) (I : Finset (Block side a)) :
    Passing S P ≃ Initial S P I × Later S P I :=
  (byBlock witness).trans (Equiv.piEquivPiSubtypeProd (· ∈ I) (Choice S P))

/-- Initial choices in distinct blocks can be selected independently. -/
theorem initial_capacity (f : Passing S P) {I : Finset (Block side a)}
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i) :
    a.factorial ^ (I.card*g) ≤ Nat.card (Initial S P I) := by
  rw [Initial, Nat.card_pi, Nat.mul_comm I.card, pow_mul]
  have h (B : I) : a.factorial ^ g ≤ Nat.card (Choice S P B.val) :=
    row_capacity (f.val B.val) (enough B.val B.property) _ (pass_rows f B.val)
  simpa only [prod_const, card_univ, Fintype.card_coe] using
    prod_le_prod (s := univ) (fun B _ => h B)

theorem evaluate_product (f : Passing S P) (I : Finset (Block side a)) :
    evaluate P (indicator side S) = Nat.card (Initial S P I) * Nat.card (Later S P I) := by
  rw [value_test, Nat.card_congr (separate f I), Nat.card_prod]

theorem identity_mass (n : ℕ) : Membership.M n (fullType (1 : Equiv.Perm (Fin n))) = 1 := by
  have hz : z (Multiset.replicate n 1) = n.factorial := by
    simpa [Padding.pad, show z 0 = 1 by simp [z]] using
      Padding.z_pad n (show 1 ∉ (0 : Multiset ℕ) by simp)
  simp [Membership.M, fullType_eq, hz, Nat.div_self (Nat.factorial_pos n)]

section Identity

variable {sides : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {P : Pattern sides a} {I : Finset (Block sides a)}

theorem input_product (f : Passing S P) (I : Finset (Block sides a)) :
    input S P = Nat.card (Initial S P I) * Nat.card (Later S P I) := by
  rw [input, identity_mass, one_mul, evaluate_product f I]

/-- Reserve a full block of n^T floor positions per later rank. -/
theorem floor_capacity (f : Passing S P)
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i)
    (room : n.factorial * n^T ≤ a.factorial ^ (I.card*g)) :
    n^T * Nat.card (Later S P I) ≤ input S P / n.factorial := by
  rw [Nat.le_div_iff_mul_le (Nat.factorial_pos _), input_product f I, mul_comm _ n.factorial,
    ← mul_assoc]
  exact Nat.mul_le_mul_right _ (room.trans (initial_capacity f enough))

end Identity

end GraphCounting.Wilf.Degrees.Reserve
