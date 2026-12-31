module

public import GraphCounting.Wilf.InsertionStripOrbits

/-! # Label order for the columns of the pattern word

The quotient of the key by n identifies a strip by its side and first
row. The remainder is the label of the column vertex. Increasing keys
put low strips first and use label order within each strip.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

variable {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

def columnKey (ha : 0 < a) (c : AllColumns side a) : ℕ :=
  ((if c.1.1 then n else 0) + (vertex c.1 ⟨0,ha⟩).val)*n + c.2.val.val

theorem columnKey_div (ha : 0 < a) (c : AllColumns side a) :
    columnKey ha c / n = (if c.1.1 then n else 0) + (vertex c.1 ⟨0,ha⟩).val := by
  rw [columnKey,Nat.mul_comm _ n,Nat.mul_add_div (Nat.zero_lt_of_lt c.2.val.isLt),
    Nat.div_eq_of_lt c.2.val.isLt,add_zero]

theorem columnKey_mod (ha : 0 < a) (c : AllColumns side a) :
    columnKey ha c % n = c.2.val.val := by
  rw [columnKey,Nat.mul_comm _ n,Nat.mul_add_mod,Nat.mod_eq_of_lt c.2.val.isLt]

theorem columnKey_lt (ha : 0 < a) (c : AllColumns side a) :
    columnKey ha c < 2*n*n := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt c.2.val.isLt),columnKey_div]
  split <;> omega

theorem columnKey_injective (ha : 0 < a) :
    Function.Injective (columnKey (side := side) ha) := by
  rintro ⟨B,v⟩ ⟨D,w⟩ eq
  have first := congrArg (· / n) eq
  have last := congrArg (· % n) eq
  rw [columnKey_div,columnKey_div] at first
  rw [columnKey_mod,columnKey_mod] at last
  have label : vertex B ⟨0,ha⟩ = vertex D ⟨0,ha⟩ := by
    apply Fin.ext
    dsimp only at first
    split_ifs at first <;> omega
  have pair : (B, (⟨0,ha⟩ : Fin a)) = (D, (⟨0,ha⟩ : Fin a)) :=
    inject_row (congrArg (classOf σ) label)
  cases pair
  exact congrArg (Sigma.mk B) (Subtype.ext (Fin.ext last))

end GraphCounting.Wilf.Insertion.Strip
