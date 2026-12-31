module

public import GraphCounting.Wilf.HeadWindow
public import GraphCounting.Wilf.PrefixVerifier

/-! # The two top-row prefixes of a machine tableau

The initial alphabet distinguishes a blank from either witness bit.
A local no-gap rule and a population determine the occupied locations
on each track. This includes prefixes of length zero.
-/

@[expose] public section

namespace GraphCounting.Wilf.HeadWindow

open Finset Sweep Windows Tiles

variable {m t : ℕ}

theorem prefix_count (ht : t ≤ m) : #{j : Fin m | j.val < t} = t := by
  refine Eq.trans ?_ (card_range t)
  apply card_bij (fun j _ => j.val)
  · exact fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  · exact fun _ _ _ _ eq => Fin.ext eq
  · intro i hi
    have lt := mem_range.mp hi
    exact ⟨⟨i, lt.trans_le ht⟩, mem_filter.mpr ⟨mem_univ _, lt⟩, rfl⟩

theorem prefix_exact {used : Fin m → Bool}
    (step : ∀ i j : Fin m, i.val + 1 = j.val → used j → used i)
    (count : #{j | used j} = t) (j : Fin m) : used j ↔ j.val < t := by
  let rec before (i j : Fin m) (le : i.val ≤ j.val) (hj : used j) : used i := by
    by_cases h : i.val = j.val
    · exact (Fin.ext h).symm ▸ hj
    let k : Fin m := ⟨j.val - 1, by omega⟩
    have he : k.val + 1 = j.val := by dsimp [k]; omega
    exact before i k (by omega) (step k j he hj)
  termination_by j.val
  decreasing_by omega
  constructor
  · intro hj
    rw [← count, ← Nat.succ_le_iff, ← prefix_count (Nat.succ_le_of_lt j.isLt)]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, before i j (Nat.le_of_lt_succ (mem_filter.mp hi).2) hj⟩
  · intro lt
    by_contra hn
    have sub : (univ.filter fun i => used i) ⊆ (univ.filter fun i : Fin m => i.val < j.val) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun le =>
        hn (before j i le (mem_filter.mp hi).2)⟩
    have := card_le_card sub
    rw [count, prefix_count j.isLt.le] at this
    omega

/-- A first-row cell records the left end and the two initial tracks.
All later cells contain a tape symbol with a state only at the head. -/
abbrev Letter (Q Γ : Type) := (Bool × Bool × Option Bool) ⊕ Symbol Q Γ

variable {Q Γ : Type}

def unary : Letter Q Γ → Bool
  | .inl (_,a,_) => a
  | .inr _ => false

def bit : Letter Q Γ → Option Bool
  | .inl (_,_,b) => b
  | .inr _ => none

def scan (init : Bool → Option Bool → Γ) (start : Q) : Letter Q Γ → Symbol Q Γ
  | .inl (first,_,b) => (if first then some start else none, init first b)
  | .inr s => s

def top (col : Mark) (w : Triple (Letter Q Γ)) : Prop :=
  w.2.1 = .inl (col.first, unary w.2.1, bit w.2.1) ∧
    ∀ b, w.2.2 = some b → (unary b → unary w.2.1) ∧ ((bit b).isSome → (bit w.2.1).isSome)

def firstRow (Q Γ : Type) (n : ℕ) (x : List Bool) (j : Fin m) : Letter Q Γ :=
  .inl (decide (j.val = 0), decide (j.val < n), x[j.val]?)

theorem firstRow_top (n : ℕ) (x : List Bool) (j : Fin m) :
    top (boundary 0 j) (window (firstRow Q Γ n x) j) := by
  refine ⟨rfl, fun b eq => ?_⟩
  unfold window at eq
  dsimp only at eq
  split at eq
  · contradiction
  · obtain rfl := Option.some.inj eq
    simp [window, firstRow, unary, bit]
    omega

theorem firstRow_injective {n b : ℕ} (hb : b ≤ m) :
    Function.Injective (fun v : Fin b → Bool =>
      (firstRow Q Γ n (List.ofFn v) : Fin m → Letter Q Γ)) := by
  intro v w eq
  funext i
  let j : Fin m := ⟨i.val, i.isLt.trans_le hb⟩
  have atIndex := congrArg bit (congrFun eq j)
  simpa [firstRow, bit, j, List.getElem?_eq_getElem, i.isLt] using atIndex

theorem read_firstRow {n b : ℕ} (hb : b ≤ m) {a : Fin m → Letter Q Γ}
    (localRule : ∀ j, top (boundary 0 j) (window a j))
    (length : #{j | unary (a j)} = n)
    (bits : #{j | (bit (a j)).isSome} = b) :
    ∃ v : Fin b → Bool, a = firstRow Q Γ n (List.ofFn v) := by
  have adjacent (i j : Fin m) (e : i.val + 1 = j.val) :=
    (localRule i).2 _ (window_overlap a i j e).1
  have u := prefix_exact (used := fun i => unary (a i))
    (fun i j e => (adjacent i j e).1) length
  have w := prefix_exact (used := fun i => (bit (a i)).isSome)
    (fun i j e => (adjacent i j e).2) bits
  let v (i : Fin b) := (bit (a ⟨i.val, i.isLt.trans_le hb⟩)).getD false
  refine ⟨v, ?_⟩
  funext j
  have flag : unary (a j) = decide (j.val < n) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact u j
  have sym : bit (a j) = (List.ofFn v)[j.val]? := by
    by_cases hj : j.val < b
    · rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn]
      have some := (w j).mpr hj
      dsimp only [v]
      cases h : bit (a j) <;> simp_all only [Option.isSome_none, Bool.false_eq_true,
        Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega)]
      exact of_not_not (fun ne => hj ((w j).mp (Option.isSome_iff_ne_none.mpr ne)))
  have init : a j = .inl ((boundary 0 j).first, unary (a j), bit (a j)) := (localRule j).1
  rw [flag, sym] at init
  exact init

end GraphCounting.Wilf.HeadWindow
