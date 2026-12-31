module

public import GraphCounting.Wilf.FamilyBatch
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Powerset

/-! # Colouring the first three layers of a finite set

Each positive layer has its own alphabet. The auxiliary zeroth
alphabet will be a singleton, making the label of the empty set and
the labels of every prime below the active interval forced.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open Finset PrimeSearch

abbrev Colour (A : Fin 4 → Type) := Σ j, A j

def tier (A : Fin 4 → Type) : Colour A → Fin 4 := Sigma.fst

abbrev Cell (V : Type) (j : Fin 4) := {s : Finset V // s.card = j.val}

abbrev Assignment (V : Type) (A : Fin 4 → Type) := ∀ j, Cell V j → A j

abbrev Placed (n : ℕ) (A : Fin 4 → Type) [∀ j, Fintype (A j)] :=
  {l : LayerPart n → Colour A // placed n (tier A) (packLabel l)}

variable {V : Type} [Fintype V] {A : Fin 4 → Type}

/-- Select cells by their colour, allowing a union of colour classes. -/
noncomputable def selected (a : Assignment V A) (j : Fin 4) (I : Finset (Colour A)) :
    Finset (Cell V j) := by
  classical
  exact univ.filter fun s => (⟨j,a j s⟩ : Colour A) ∈ I

@[simp] theorem mem_selected {a : Assignment V A} {j : Fin 4} {I : Finset (Colour A)}
    {s : Cell V j} : s ∈ selected a j I ↔ (⟨j,a j s⟩ : Colour A) ∈ I := by
  classical
  simp [selected]

variable [DecidableEq V] [∀ j, Fintype (A j)]

/-- The three observable quantities, on subsets of the original
vertex type. Overlap counts each unordered pair once. -/
noncomputable def quantity (a : Assignment V A) : Statistic (tier A) → ℕ
  | .population j I _ _ => (selected a j I).card
  | .containment j k I J _ _ _ _ =>
      ((selected a j I ×ˢ selected a k J).filter fun z => z.1.val ⊆ z.2.val).card
  | .overlap I _ =>
      ((selected a 2 I).offDiag.filter fun z => (z.1.val ∩ z.2.val).Nonempty).card / 2

end GraphCounting.Wilf.Support
