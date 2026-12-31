module

public import GraphCounting.Wilf.LocalDivisionTree

/-! # Space for the internal vertices of a prefix tree

A nonempty prefix can be reconstructed from its depth and one completing
leaf. Empty prefixes need only the root, even if it has no leaves.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision

open Finset
open scoped Classical

variable {A I J K β : Type} [AddCommMonoid A] [Fintype I] [Fintype J] [Fintype K]
    {a : I → A} {b : J → A} {c : K → A}
    {D C L d : ℕ} {r : A → ℤ}

namespace Stage

/-- Bound the number of vertices and the numerator at each one. -/
structure Space (s : Stage a b) (r : A → ℤ) (L D C : ℕ) : Prop where
  vertices : Fintype.card s.Node ≤ D
  excess : ∀ v, |s.excess r v| ≤ (C : ℤ) * L

variable {s : Stage a b} {t : Stage b c}

theorem Space.reverse (hs : s.Space r L D C) : s.reverse.Space r L D C where
  vertices := hs.vertices
  excess v := by rw [s.excess_reverse r v,abs_neg]; exact hs.excess v

theorem Space.connect {D' : ℕ} (hs : s.Space r L D C) (ht : t.Space r L D' C) :
    (s.connect t).Space r L (D+D') C where
  vertices := by
    change Fintype.card (s.Node ⊕ t.Node) ≤ _
    rw [Fintype.card_sum]
    exact Nat.add_le_add hs.vertices ht.vertices
  excess v := by
    change s.Node ⊕ t.Node at v
    cases v with
    | inl i => rw [excess_left]; exact hs.excess i
    | inr j => rw [excess_right]; exact ht.excess j

end Stage

namespace Words

variable [DecidableEq I] [Fintype β] [DecidableEq β]
    {T : Words I J β d} (P : T.Tree a b)

/-- The root and the prefixes of positive depth have separate descriptions. -/
theorem Tree.vertices :
    Fintype.card P.stage.Node ≤ Fintype.card I + (d+1)*Fintype.card J := by
  let key : I ⊕ (Fin (d+1) × J) → I × List β :=
    Sum.elim (fun i => (i,[])) (fun p => T.tag p.1.val p.2)
  have subset : univ.image P.label ⊆ univ.image key := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    obtain ⟨length,empty|⟨j,e⟩⟩ := P.valid v
    · exact mem_image.mpr ⟨.inl (P.label v).1,mem_univ _,Prod.ext rfl empty.symm⟩
    · exact mem_image.mpr ⟨.inr (⟨_,Nat.lt_succ_of_le length⟩,j),mem_univ _,e⟩
  have bound := (card_le_card subset).trans card_image_le
  rw [card_image_of_injective _ P.unique, card_univ, card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin] at bound
  exact bound

theorem Tree.space (hi : Fintype.card I ≤ D) (hj : Fintype.card J ≤ D)
    (height : d+2 ≤ C) (letters : Fintype.card β ≤ C)
    (hr : r 0 = 0) (range : ∀ x, 0 ≤ r x ∧ r x ≤ L) :
    P.stage.Space r L (C*D) C where
  vertices := P.vertices.trans (by
    have le := Nat.add_le_add hi (Nat.mul_le_mul_left (d+1) hj)
    rw [Nat.add_comm D, ← Nat.succ_mul] at le
    exact le.trans (Nat.mul_le_mul_right _ height))
  excess v := by
    rw [P.excess r hr, abs_le]
    have bound := T.difference_bound b range (P.label v)
    have low := Int.ofNat_le.mpr (Nat.mul_le_mul_right L letters)
    have high := Int.ofNat_le.mpr (Nat.mul_le_mul_right L (show 1 ≤ C by omega))
    simp only [Nat.cast_mul, Nat.one_mul] at low high
    omega

end Words

theorem Network.carry_le (G : Network) (v : G.Node)
    (le : |G.excess v| ≤ (C : ℤ) * G.L) : (G.carry v).natAbs ≤ C := by
  have pos : (0 : ℤ) < G.L := Int.ofNat_lt.mpr G.positive
  rw [← G.mul_carry, abs_mul, abs_of_pos pos, mul_comm (C : ℤ)] at le
  exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs]; exact le_of_mul_le_mul_left le pos)

theorem Network.copies (G : Network) (vertices : Fintype.card G.Node ≤ D)
    (excess : ∀ v, |G.excess v| ≤ (C : ℤ) * G.L) : Fintype.card G.Copy ≤ D*C := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s := univ) (fun v _ => (Fintype.card_fin _).trans_le (G.carry_le v (excess v)))).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ vertices

theorem Network.floor_le (G : Network) {R : ℕ} (total : ∑ i, G.weight i = G.L * R) :
    Fintype.card G.Position ≤ R := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  apply le_of_mul_le_mul_left _ G.positive
  rw [mul_sum, ← total]
  exact sum_le_sum fun i _ => Nat.mul_div_le _ _

end GraphCounting.Wilf.LocalDivision
