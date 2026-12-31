module

public import GraphCounting.Wilf.SupportQuantity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Coloured subsets and the graph-counting oracle

Every test on a fixed list of support statistics accepts exactly as
many abstract colourings as placed labellings. The equivalence is used
only for the counting identity. The batch implementation can keep the
same list of statistics and the same test.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open Finset PrimeSearch

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Fin 4 → Type} [∀ j, Fintype (A j)]
variable {n : ℕ} {α : Type}

/-- A fixed linear order on the finite label alphabet. -/
noncomputable abbrev colourOrder (A : Fin 4 → Type) [∀ j, Fintype (A j)] :
    LinearOrder (Colour A) :=
  LinearOrder.lift' (Fintype.equivFin (Colour A)) (Fintype.equivFin (Colour A)).injective

variable (what : α → Statistic (tier A)) (test : (α → ℕ) → Bool)

/-- The test applied directly to the colouring of the abstract vertex set. -/
abbrev Accepted (V : Type) [Fintype V] [DecidableEq V]
    (what : α → Statistic (tier A)) (test : (α → ℕ) → Bool) :=
  {a : Assignment V A // test (fun i => quantity a (what i)) = true}

theorem mem_familyLabels {l : LayerPart n → Colour A} :
    l ∈ familyLabels n what test ↔ placed n (tier A) (packLabel l) ∧
      test (fun i => (what i).quantity n (packLabel l)) = true := by
  classical
  simp [familyLabels]

/-- Keep the placement predicate in the subtype while applying the remaining test. -/
def subtypeFibre {β : Type} (P Q : β → Prop) (s : Finset β)
    (h : ∀ b, b ∈ s ↔ P b ∧ Q b) : {b : Subtype P // Q b.val} ≃ ↥s where
  toFun b := ⟨b.val.val, (h _).mpr ⟨b.val.property, b.property⟩⟩
  invFun b := ⟨⟨b.val, ((h _).mp b.property).1⟩, ((h _).mp b.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def forgetPlacement (n : ℕ) :
    {l : Placed n A // test (fun i => (what i).quantity n (packLabel l.val)) = true} ≃
      ↥(familyLabels n what test) :=
  subtypeFibre (fun l => placed n (tier A) (packLabel l))
    (fun l => test (fun i => (what i).quantity n (packLabel l)) = true)
    (familyLabels n what test) (fun l => mem_familyLabels (l := l) what test)

variable [Unique (A 0)]

noncomputable def familyLabelsEquiv (hn : 0 < n) (size : Fintype.card V = n) :
    Accepted V what test ≃ ↥(familyLabels n what test) :=
  (Equiv.subtypeEquiv (placedEquiv A hn size) (fun a => by
    simp only [quantity_eq hn size])).trans (forgetPlacement what test n)

/-- The auxiliary primes and the choice of prime coordinates carry
no multiplicity. -/
theorem familyLabels_card (hn : 0 < n) (size : Fintype.card V = n) :
    (familyLabels n what test).card = Nat.card (Accepted V what test) := by
  classical
  rw [Nat.card_congr (familyLabelsEquiv what test hn size),
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem familyLabels_card_filter (hn : 0 < n) (size : Fintype.card V = n) :
    (familyLabels n what test).card =
      (univ.filter fun a : Assignment V A => test (fun i => quantity a (what i)) = true).card := by
  classical
  rw [familyLabels_card what test hn size, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

end GraphCounting.Wilf.Support
