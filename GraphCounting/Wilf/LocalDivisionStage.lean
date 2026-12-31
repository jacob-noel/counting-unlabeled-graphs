module

public import GraphCounting.Wilf.LocalDivision
public import Mathlib.Data.Fintype.Sum

/-! # Building addition networks

A stage has values at both boundaries. A split divides one sum into its
constituents. Joins reverse the wires, and consecutive stages share each
boundary value on a single wire. An additive map acts on whole edge values.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision

open Finset

variable {A B I J K : Type} [AddCommMonoid A] [AddCommMonoid B]
  [Fintype I] [Fintype J] [Fintype K]

/-- Sum the values at the children of a given parent. -/
def grouped [DecidableEq I] (p : J → I) (a : J → A) (i : I) : A :=
  ∑ j with p j = i, a j

@[simp] theorem grouped_id [DecidableEq I] (a : I → A) (i : I) :
    grouped id a i = a i := by
  simp [grouped, sum_filter]

omit [Fintype I] in
@[simp] theorem grouped_empty [DecidableEq I] (p : Empty → I) (a : Empty → A) (i : I) :
    grouped p a i = 0 := by
  simp [grouped]

omit [Fintype I] in
theorem map_grouped [DecidableEq I] (f : A →+ B) (p : J → I) (a : J → A) (i : I) :
    f (grouped p a i) = grouped p (f ∘ a) i := by
  simp [grouped]

omit [Fintype I] in
/-- Grouping in two steps gives the same sum, even for empty fibres. -/
theorem grouped_comp [DecidableEq I] [DecidableEq J] (p : J → I) (q : K → J)
    (a : K → A) : grouped p (grouped q a) = grouped (p ∘ q) a := by
  funext i
  unfold grouped
  rw [sum_fiberwise_eq_sum_filter]
  simp

/-- Intermediate values and all incidences are specified by the stage.
Both boundaries may be empty. -/
structure Stage (a : I → A) (b : J → A) where
  Node : Type
  Wire : Type
  [nodes : Fintype Node]
  [wires : Fintype Wire]
  [nodeEq : DecidableEq Node]
  enter : I → Node
  leave : J → Node
  head : Wire → Node
  tail : Wire → Node
  value : Wire → A
  balance : ∀ v, grouped enter a v + grouped head value v =
    grouped tail value v + grouped leave b v

attribute [instance] Stage.nodes Stage.wires Stage.nodeEq

namespace Stage

variable {a : I → A} {b : J → A} {c : K → A}

/-- A parent with no children has value zero and still has a node. -/
def split [DecidableEq I] (p : J → I) (h : a = grouped p b) : Stage a b where
  Node := I
  Wire := Empty
  enter := id
  leave := p
  head := Empty.elim
  tail := Empty.elim
  value := Empty.elim
  balance i := by simp [h]

def reverse (s : Stage a b) : Stage b a where
  Node := s.Node
  Wire := s.Wire
  enter := s.leave
  leave := s.enter
  head := s.tail
  tail := s.head
  value := s.value
  balance v := by rw [add_comm, ← s.balance v, add_comm]

def map (s : Stage a b) (f : A →+ B) : Stage (f ∘ a) (f ∘ b) where
  Node := s.Node
  Wire := s.Wire
  enter := s.enter
  leave := s.leave
  head := s.head
  tail := s.tail
  value := f ∘ s.value
  balance v := by
    simpa only [map_add, map_grouped] using congrArg f (s.balance v)

section Glue

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

private theorem grouped_add (p : I → X ⊕ Y) (q : J → X ⊕ Y)
    (u : I → A) (v : J → A) (z : X ⊕ Y) :
    grouped (Sum.elim p q) (Sum.elim u v) z = grouped p u z + grouped q v z := by
  simp [grouped, sum_filter, Fintype.sum_sum_type]
  rfl

private theorem left_same (p : I → X) (u : I → A) (x : X) :
    grouped ((Sum.inl : X → X ⊕ Y) ∘ p) u (.inl x) = grouped p u x := by
  simp [grouped]

private theorem right_same (p : I → Y) (u : I → A) (y : Y) :
    grouped ((Sum.inr : Y → X ⊕ Y) ∘ p) u (.inr y) = grouped p u y := by
  simp [grouped]

private theorem left_other (p : I → X) (u : I → A) (y : Y) :
    grouped (Sum.inl ∘ p) u (.inr y) = 0 := by
  simp [grouped]

private theorem right_other (p : I → Y) (u : I → A) (x : X) :
    grouped (Sum.inr ∘ p) u (.inl x) = 0 := by
  simp [grouped]

/-- Each index of the shared boundary labels a single internal wire. -/
def connect (s : Stage a b) (t : Stage b c) : Stage a c where
  Node := s.Node ⊕ t.Node
  Wire := s.Wire ⊕ J ⊕ t.Wire
  enter := Sum.inl ∘ s.enter
  leave := Sum.inr ∘ t.leave
  head := Sum.elim (Sum.inl ∘ s.head) (Sum.elim (Sum.inr ∘ t.enter) (Sum.inr ∘ t.head))
  tail := Sum.elim (Sum.inl ∘ s.tail) (Sum.elim (Sum.inl ∘ s.leave) (Sum.inr ∘ t.tail))
  value := Sum.elim s.value (Sum.elim b t.value)
  balance v := by
    cases v <;>
      simp only [grouped_add, left_same, right_same, left_other, right_other,
        add_zero, zero_add, s.balance, t.balance]

/-- Net incoming value after applying an arbitrary scalar readout, such as
the canonical representative modulo L. This need not respect addition. -/
def excess (s : Stage a b) (r : A → ℤ) (v : s.Node) : ℤ :=
  grouped s.enter (r ∘ a) v + grouped s.head (r ∘ s.value) v -
    (grouped s.tail (r ∘ s.value) v + grouped s.leave (r ∘ b) v)

theorem excess_split [DecidableEq I] (p : J → I) (h : a = grouped p b)
    (r : A → ℤ) (v : I) :
    (split p h).excess r v = r (a v) - grouped p (r ∘ b) v := by
  change grouped id (r ∘ a) v + grouped (Empty.elim : Empty → I) (Empty.elim : Empty → ℤ) v -
    (grouped (Empty.elim : Empty → I) (Empty.elim : Empty → ℤ) v + grouped p (r ∘ b) v) = _
  simp

theorem excess_reverse (s : Stage a b) (r : A → ℤ) (v : s.Node) :
    s.reverse.excess r v = -s.excess r v := by
  simp only [excess, neg_sub]
  exact congrArg₂ (· - ·) (add_comm _ _) (add_comm _ _)

omit [AddCommMonoid A] [Fintype I] [Fintype J] in
private theorem read_sum (r : A → ℤ) (u : I → A) (v : J → A) :
    r ∘ Sum.elim u v = Sum.elim (r ∘ u) (r ∘ v) := by
  funext w
  cases w <;> rfl

theorem excess_left (s : Stage a b) (t : Stage b c) (r : A → ℤ) (v : s.Node) :
    (s.connect t).excess r (.inl v) = s.excess r v := by
  simp only [excess, connect, read_sum, grouped_add, left_same, right_other, add_zero]
  simp [grouped]

theorem excess_right (s : Stage a b) (t : Stage b c) (r : A → ℤ) (v : t.Node) :
    (s.connect t).excess r (.inr v) = t.excess r v := by
  simp only [excess, connect, read_sum, grouped_add, right_same, left_other, zero_add]
  simp [grouped]

end Glue

/-- Apply an additive operation to a finished calculation. The two
boundary checks suffice to invoke local division. -/
def network {R : Type} [CommRing R] {L : ℕ} (positive : 0 < L)
    (ρ : R →+ ZMod L) (one : ρ 1 = 1) (s : Stage a b) (f : A →+ R) (w : I → ℕ)
    (initial : ∀ i, f (a i) = w i) (final : ∀ j, f (b j) = 0) : Network where
  L := L
  positive := positive
  A := R
  project := ρ
  one := one
  Input := I
  Node := s.Node
  Wire := s.Wire
  Output := J
  weight := w
  value := f ∘ s.value
  enter := s.enter
  head := s.head
  tail := s.tail
  leave := s.leave
  balance v := by
    simpa only [grouped, Function.comp_apply, initial, final] using! (s.map f).balance v

/-- The residue supplied to an individual node by any finished network. -/
theorem network_excess {R : Type} [CommRing R] {L : ℕ} (positive : 0 < L)
    (ρ : R →+ ZMod L) (one : ρ 1 = 1) (s : Stage a b) (f : A →+ R) (w : I → ℕ)
    (initial : ∀ i, f (a i) = w i) (final : ∀ j, f (b j) = 0) (v : s.Node) :
    (network positive ρ one s f w initial final).excess v =
      s.excess (fun u => ((ρ (f u)).val : ℤ)) v := by
  simp [network, Network.excess, Network.remainder, excess, grouped, initial, final]
  rfl

end Stage

end GraphCounting.Wilf.LocalDivision
