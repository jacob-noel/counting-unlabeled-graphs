module

public import GraphCounting.Wilf.CycleType
public import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.GetD

/-! # Consecutive cycle blocks

The entry at index `i` occupies the half-open interval starting at the sum
of the preceding lengths. Labels in each interval advance cyclically.
-/

@[expose] public section

namespace GraphCounting.Wilf.Consecutive

abbrev Site (L : List ℕ) := Σ i : Fin L.length, Fin L[i.val]

def label (L : List ℕ) (x : Site L) : ℕ :=
  (L.take x.1.val).sum + x.2.val

/-- Each block ends no later than the start of any following block. -/
private theorem end_le (L : List ℕ) (i : Fin L.length) {j : ℕ} (h : i.val < j) :
    (L.take i.val).sum + L[i.val] ≤ (L.take j).sum := by
  have split := congrArg List.sum (List.take_append_drop (i.val + 1) (L.take j))
  rw [List.sum_append, List.take_take, min_eq_left h, List.take_succ_eq_append_getElem i.isLt,
    List.sum_append, List.sum_singleton] at split
  exact split ▸ Nat.le_add_right _ _

theorem label_lt_start (L : List ℕ) (x : Site L) {j : ℕ} (h : x.1.val < j) :
    label L x < (L.take j).sum :=
  lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) (end_le L x.1 h)

private theorem contains_iff (L : List ℕ) (x : Site L) (i : Fin L.length) :
    ((L.take i.val).sum ≤ label L x ∧ label L x < (L.take i.val).sum + L[i.val]) ↔
      i = x.1 := by
  constructor
  · rintro ⟨lo, hi⟩
    rcases lt_trichotomy i x.1 with h | h | h
    · exact False.elim (hi.not_ge ((end_le L i h).trans (Nat.le_add_right _ _)))
    · exact h
    · exact False.elim (lo.not_gt (label_lt_start L x h))
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.2.isLt _⟩

private theorem label_injective (L : List ℕ) : Function.Injective (label L) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ eq
  have h : i = j := by
    apply (contains_iff L ⟨j, v⟩ i).mp
    rw [← eq]
    exact (contains_iff L ⟨i, u⟩ i).mpr rfl
  subst j
  have : u = v := Fin.ext (Nat.add_left_cancel eq)
  rw [this]

def toFin (L : List ℕ) {n : ℕ} (size : L.sum = n) (x : Site L) : Fin n :=
  ⟨label L x, by simpa [size] using label_lt_start L x x.1.isLt⟩

theorem toFin_bijective (L : List ℕ) {n : ℕ} (size : L.sum = n) :
    Function.Bijective (toFin L size) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun _ _ h => label_injective L (congrArg Fin.val h), ?_⟩
  simp only [Site, Fintype.card_sigma, Fintype.card_fin]
  change ∑ i, L.get i = n
  rw [← List.sum_ofFn, List.ofFn_get, size]

/-- Place the blocks consecutively in the order of the list. -/
def labels (L : List ℕ) {n : ℕ} (size : L.sum = n) : Site L ≃ Fin n where
  toFun := toFin L size
  invFun := Fintype.bijInv (toFin_bijective L size)
  left_inv := Fintype.leftInverse_bijInv (toFin_bijective L size)
  right_inv := Fintype.rightInverse_bijInv (toFin_bijective L size)

theorem labels_val (L : List ℕ) {n : ℕ} (size : L.sum = n) (x : Site L) :
    (labels L size x).val = label L x := rfl

/-- Scan the intervals, taking the cyclic successor in the unique
block containing the vertex. Out-of-range inputs return zero. -/
def nextLabel (L : List ℕ) (v : ℕ) : ℕ :=
  ((List.range L.length).map fun i =>
    let start := (L.take i).sum
    let len := L.getD i 0
    if start ≤ v ∧ v < start + len then start + (v - start + 1) % len else 0).sum

theorem nextLabel_eq (L : List ℕ) (x : Site L) :
    nextLabel L (label L x) = (L.take x.1.val).sum + (x.2.val + 1) % L[x.1.val] := by
  unfold nextLabel
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.sum_eq_single_of_mem x.1.val (Finset.mem_range.mpr x.1.isLt)]
  · simp only [List.getD_eq_getElem L 0 x.1.isLt, ite_eq_left ((contains_iff L x x.1).mpr rfl)]
    rw [label, Nat.add_sub_cancel_left]
  · intro i hi ne
    have lt := Finset.mem_range.mp hi
    simp only [List.getD_eq_getElem L 0 lt]
    apply ite_eq_right
    exact fun h => ne (congrArg Fin.val ((contains_iff L x ⟨i, lt⟩).mp h))

end GraphCounting.Wilf.Consecutive
