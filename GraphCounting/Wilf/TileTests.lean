module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-! # Boundary data and local predicates on a square -/

@[expose] public section

namespace GraphCounting.Wilf.Tiles

abbrev Square (m : ℕ) (α : Type) := Fin m → Fin m → α

/-- The three bits available on one vertex. -/
structure Mark where
  first : Bool
  last : Bool
  input : Bool
  deriving DecidableEq, Fintype

variable {m : ℕ} {α : Type}

/-- Mark on a ranked position in the square. -/
def boundary (ℓ : ℕ) (i : Fin m) : Mark :=
  ⟨decide (i.val = 0), decide (i.val + 1 = m), decide (i.val < ℓ)⟩

/-- A fixed system of site, vertical and horizontal predicates.
The site test receives the row mark before the column mark. -/
structure Rules (α : Type) where
  site : Mark → Mark → α → Prop
  vertical : α → α → Prop
  horizontal : α → α → Prop

/-- The ordinary square-grid conditions, with adjacent position indices
written as equalities of natural numbers. -/
structure Grid (R : Rules α) (ℓ : ℕ) (A : Square m α) : Prop where
  site : ∀ i j, R.site (boundary ℓ i) (boundary ℓ j) (A i j)
  vertical : ∀ i i' j, i.val + 1 = i'.val → R.vertical (A i j) (A i' j)
  horizontal : ∀ i j j', j.val + 1 = j'.val → R.horizontal (A i j) (A i j')

end GraphCounting.Wilf.Tiles
