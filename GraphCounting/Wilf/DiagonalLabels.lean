module

public import GraphCounting.Wilf.DiagonalOrder
public import GraphCounting.Wilf.IncidenceVector
public import GraphCounting.Wilf.DiagonalBoundary
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-! # The four point colors and the two sorts of mixed pairs, §§6.1–6.3 -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Support Tiles
open scoped Classical

abbrev Tag := Bool × Bool
abbrev Data (α : Type) := Fin 3 × Tile α

inductive Edge (α : Type)
  | filler (c : Tag)
  | plain (axis : Bool)
  | arrow (src : Tag)
  | cell (row column : Bool) (x : Data α)
  deriving Fintype

abbrev Face (α : Type) := Option (Tag × Data α)

abbrev alphabet (α : Type) : Fin 4 → Type
  | 0 => Unit
  | 1 => Tag
  | 2 => Edge α
  | 3 => Face α

instance finiteAlphabet (α : Type) [Fintype α] : ∀ j, Fintype (alphabet α j)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Tag)
  | 2 => inferInstanceAs (Fintype (Edge α))
  | 3 => inferInstanceAs (Fintype (Face α))

instance uniqueZero (α : Type) : Unique (alphabet α 0) := inferInstanceAs (Unique Unit)

variable {V α : Type}

/-- Coordinates first distinguish rows from columns, then the two
alternating colors. An arrow records the full color of its source. -/
def permits (c : Tag) : Edge α → Prop
  | .filler d => c = d
  | .plain a => c.1 = a
  | .arrow d => c.1 = d.1
  | .cell r k _ => c = (false,r) ∨ c = (true,k)

def compareData (R : Rules α) (a : Bool) (x y : Data α) : Prop :=
  if a then y.1 ≤ x.1 ∧ horizontal R x.2 y.2
  else x.1 ≤ y.1 ∧ vertical R x.2 y.2

def accepts (R : Rules α) (e : Edge α) (f : Face α) : Prop :=
  match f with
  | none => True
  | some (c,x) =>
    match e with
    | .arrow d => c = d
    | .cell r k y =>
      if (if c.1 then k else r) = c.2 then y = x else compareData R c.1 x y
    | _ => False

def zero : Edge α → Prop
  | .cell _ _ x => x.1 = 1
  | _ => False

def carrying (P : Tile α → Prop) : Edge α → Prop
  | .cell _ _ x => P x.2
  | _ => False

abbrev Pairs (V : Type) := Cell V 2
abbrev Triples (V : Type) := Cell V 3

structure Drawing (V α : Type) where
  color : V → Tag
  label : Pairs V → Edge α

def num {ι β : Type} [Fintype ι] (f : ι → β) (P : β → Prop) : ℕ :=
  (univ.filter fun i => P (f i)).card

def quota (m : ℕ) (b : Bool) := if b then m/2 else m/2+1

variable [DecidableEq V]

def pair (x y : V) (h : x ≠ y) : Pairs V := ⟨{x,y},card_pair_eq_two_iff.mpr h⟩

theorem pair_symm (x y : V) (h : x ≠ y) : pair x y h = pair y x h.symm :=
  Subtype.ext (pair_comm _ _)

theorem pair_eq {x y u v : V} {h : x ≠ y} {k : u ≠ v} :
    pair x y h = pair u v k ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro eq
    have mem (z : V) : z = x ∨ z = y ↔ z = u ∨ z = v := by
      simpa [pair] using show z ∈ (pair x y h).val ↔ z ∈ (pair u v k).val by rw [eq]
    have := (mem x).mp (.inl rfl)
    have := (mem y).mp (.inr rfl)
    grind
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact pair_symm _ _ _

theorem pair_cases (s : Pairs V) : ∃ x y, ∃ h : x ≠ y, s = pair x y h := by
  obtain ⟨x,y,h,e⟩ := card_eq_two.mp s.property
  exact ⟨x,y,h,Subtype.ext e⟩

namespace Drawing

variable (d : Drawing V α) (x y : V)

def edge : Edge α := if h : x = y then .filler (d.color x) else d.label (pair x y h)

@[simp] theorem edge_pair (h : x ≠ y) : d.label (pair x y h) = d.edge x y := by
  simp [edge,h]

theorem symm : d.edge x y = d.edge y x := by
  by_cases h : x = y
  · rw [h]
  · rw [← d.edge_pair _ _ h, pair_symm, d.edge_pair]

def cross (a : Bool) (i j : Bool) (z : Data α) : Edge α :=
  if a then .cell j i z else .cell i j z

def Arrow : Prop := d.edge x y = .arrow (d.color x)
def axis (x : V) : Bool := (d.color x).1
def bit (x : V) : Bool := (d.color x).2

instance [Nonempty α] : Nonempty (Data α) :=
  ⟨0, ⟨fun _ => false, Classical.arbitrary α⟩⟩

def get [Nonempty α] : Data α :=
  match d.edge x y with
  | .cell _ _ z => z
  | _ => Classical.arbitrary _

theorem get_symm [Nonempty α] : d.get x y = d.get y x := by
  unfold get
  rw [d.symm]

def Matches (P : Edge α → Prop) : Prop :=
  ∀ s t, P (d.label s) → P (d.label t) → (s.val ∩ t.val).Nonempty → s = t

variable [Fintype V]

def group (a : Bool) := univ.filter fun x => d.axis x = a
def arrows (a : Bool) := univ.filter fun e : V × V => d.axis e.1 = a ∧ d.Arrow e.1 e.2

structure Base (m : ℕ) : Prop where
  points : ∀ c : Tag, num d.color (· = c) = quota m c.2
  fillers : ∀ c : Tag, num d.label (· = .filler c) = (quota m c.2).choose 2
  ends : ∀ x s, x ∈ s.val → permits (d.color x) (d.label s)

structure Tests (m : ℕ) : Prop extends d.Base m where
  count : ∀ c, num d.label (· = .arrow c) = m/2
  matching : ∀ c, d.Matches (· = .arrow c)
  zeros : num d.label zero = m
  disjoint : d.Matches zero

end Drawing

end GraphCounting.Wilf.Diagonal
