module

public import GraphCounting.Wilf.Windows
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.DeriveFintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The four exterior marks

The mark on either side of a shared edge is forbidden. Thus each
direction admits at most m marks. The four quotas of m are equivalent
to the single weighted sum 4m, which forces every exposed side.
-/

@[expose] public section

namespace GraphCounting.Wilf.Diagonal

open Finset Tiles

structure Tile (α : Type) where
  sides : Fin 4 → Bool
  symbol : α
  deriving Fintype

variable {m : ℕ} {α : Type}

abbrev Point (m : ℕ) := Fin m × Fin m
abbrev Test (α : Type) := Mark → Mark → α → Bool

def adjacent (V H : α → α → Prop) (A : Square m α) : Prop :=
  (∀ i k j : Fin m, i.val + 1 = k.val → V (A i j) (A k j)) ∧
  (∀ i k j : Fin m, k.val + 1 = j.val → H (A i k) (A i j))

def Tile.row (t : Tile α) : Mark := ⟨t.sides 0, t.sides 1, false⟩
def Tile.col (t : Tile α) : Mark := ⟨t.sides 2, t.sides 3, false⟩

def site (R : Rules α) (t : Tile α) : Prop := R.site t.row t.col t.symbol

def inspect (L : Test α) (t : Tile α) := L t.row t.col t.symbol

def Good (R : Rules α) (L W : Test α) (ℓ b : ℕ) (A : Square m α) : Prop :=
  Grid R 0 A ∧ Windows.population 0 L A = ℓ ∧ Windows.population 0 W A = b

def vertical (R : Rules α) (u v : Tile α) : Prop :=
  u.sides 1 = false ∧ v.sides 0 = false ∧ R.vertical u.symbol v.symbol

def horizontal (R : Rules α) (u v : Tile α) : Prop :=
  u.sides 3 = false ∧ v.sides 2 = false ∧ R.horizontal u.symbol v.symbol

def exposed (i j : Fin m) : Fin 4 → Bool :=
  ![decide (i.val = 0), decide (i.val + 1 = m), decide (j.val = 0), decide (j.val + 1 = m)]

def decorate (A : Square m α) : Square m (Tile α) := fun i j => ⟨exposed i j, A i j⟩

def bare (B : Square m (Tile α)) : Square m α := fun i j => (B i j).symbol

@[simp] theorem bare_decorate (A : Square m α) : bare (decorate A) = A := rfl

@[simp] theorem row_decorate (A : Square m α) (i j : Fin m) :
    (decorate A i j).row = boundary 0 i := by simp [decorate, Tile.row, exposed, boundary]

@[simp] theorem col_decorate (A : Square m α) (i j : Fin m) :
    (decorate A i j).col = boundary 0 j := by simp [decorate, Tile.col, exposed, boundary]

def sideSet (B : Square m (Tile α)) (s : Fin 4) :=
  univ.filter fun e : Point m => (B e.1 e.2).sides s = true

def outside (m : ℕ) (s : Fin 4) :=
  univ.filter fun e : Point m => exposed e.1 e.2 s = true

private theorem outside_card (hm : 0 < m) (s : Fin 4) : (outside m s).card = m := by
  let a : Fin m := ⟨0,hm⟩
  let b : Fin m := ⟨m-1,by omega⟩
  let points : Fin 4 → Fin m → Point m := ![fun j => (a,j), fun j => (b,j),
    fun i => (i,a), fun i => (i,b)]
  have inj : Function.Injective (points s) := by
    intro x y h
    fin_cases s <;> simpa [points] using h
  have eq : outside m s = univ.image (points s) := by
    ext ⟨i,j⟩
    fin_cases s <;> simp [outside, points, exposed, a, b, Fin.ext_iff] <;> omega
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

variable {R : Rules α} {B : Square m (Tile α)}

private theorem side_subset (h : adjacent (vertical R) (horizontal R) B) (s : Fin 4) :
    sideSet B s ⊆ outside m s := by
  rintro ⟨i,j⟩ he
  have mark : (B i j).sides s = true := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  fin_cases s <;> simp [exposed] <;> by_contra miss
  · have := (h.1 ⟨i.val-1, by omega⟩ i j (by simp; omega)).2.1
    exact Bool.false_ne_true (this.symm.trans mark)
  · have := (h.1 i ⟨i.val+1, by omega⟩ j rfl).1
    exact Bool.false_ne_true (this.symm.trans mark)
  · have := (h.2 i ⟨j.val-1, by omega⟩ j (by simp; omega)).2.1
    exact Bool.false_ne_true (this.symm.trans mark)
  · have := (h.2 i j ⟨j.val+1, by omega⟩ rfl).1
    exact Bool.false_ne_true (this.symm.trans mark)

/-- The fixed four population tests are exactly the weighted boundary
condition of §6.3 in the presence of the adjacency tests. -/
theorem total_iff (hm : 0 < m) (h : adjacent (vertical R) (horizontal R) B) :
    (∑ s, (sideSet B s).card) = 4*m ↔ ∀ s, (sideSet B s).card = m := by
  have le (s : Fin 4) (_ : s ∈ univ) : (sideSet B s).card ≤ m :=
    (card_le_card (side_subset h s)).trans_eq (outside_card hm s)
  have sum : (∑ _ : Fin 4, m) = 4*m := by simp
  rw [← sum, sum_eq_sum_iff_of_le le]
  simp

theorem forced (hm : 0 < m) (h : adjacent (vertical R) (horizontal R) B)
    (total : (∑ s, (sideSet B s).card) = 4*m) : B = decorate (bare B) := by
  have eq (s : Fin 4) := eq_of_subset_of_card_le (side_subset h s)
    ((outside_card hm s).trans ((total_iff hm h).mp total s).symm).le
  funext i j
  have sides : (B i j).sides = exposed i j := by
    funext s
    apply Bool.eq_iff_iff.mpr
    have := congrArg (fun t : Finset (Point m) => (i,j) ∈ t) (eq s)
    simpa [sideSet, outside] using this
  change B i j = ⟨exposed i j, (B i j).symbol⟩
  rw [← sides]

theorem side_decorate (hm : 0 < m) (A : Square m α) (s : Fin 4) :
    (sideSet (decorate A) s).card = m := outside_card hm s

theorem adjacent_decorate (R : Rules α) (A : Square m α) :
    adjacent (vertical R) (horizontal R) (decorate A) ↔ adjacent R.vertical R.horizontal A := by
  constructor
  · exact fun h => ⟨fun i k j e => (h.1 i k j e).2.2, fun i k j e => (h.2 i k j e).2.2⟩
  · intro h
    constructor
    · intro i k j e
      exact ⟨by simp [decorate, exposed]; omega, by simp [decorate, exposed]; omega, h.1 i k j e⟩
    · intro i k j e
      exact ⟨by simp [decorate, exposed]; omega, by simp [decorate, exposed]; omega, h.2 i k j e⟩

end GraphCounting.Wilf.Diagonal
