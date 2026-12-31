module

public import GraphCounting.Wilf.DegreeReflectionInjection
import Mathlib.Data.List.GetD
import Mathlib.Data.List.FinRange

/-! # Computing a reflection on adjacency matrices

The matrix and degree vector are stored in label order. Each visit is
found by testing prefix sums. The code works for arbitrary lists, with
correctness on the canonical encoding of each labeled graph.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

open Finset
open scoped Classical

abbrev Board := List (List Bool)

variable {n : ℕ}

noncomputable def board (G : SimpleGraph (Fin n)) :=
  List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)

def read (B : Board) (i j : ℕ) := (B.getD i []).getD j false

def make (n : ℕ) (f : ℕ → ℕ → Bool) :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

theorem read_board (G : SimpleGraph (Fin n)) (i j : Fin n) :
    read (board G) i.val j.val = decide (G.Adj i j) := by
  rw [read, board, List.getD_eq_getElem (n := i.val) _ _ (by rw [List.length_ofFn]; exact i.isLt),
    List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]

theorem board_injective : Function.Injective (board (n := n)) := by
  intro G H e
  ext i j
  have eq := congrArg (fun B => read B i.val j.val) e
  simpa only [read_board,decide_eq_decide] using eq

theorem range_map {α : Type} {f : ℕ → α} {g : Fin n → α}
    (eq : ∀ i, f i.val = g i) :
    (List.range n).map f = List.ofFn g := by
  rw [← List.map_coe_finRange_eq_range,List.map_map,List.ofFn_eq_map]
  exact List.map_congr_left (fun i _ => eq i)

theorem make_eq (G : SimpleGraph (Fin n)) {f : ℕ → ℕ → Bool}
    (eq : ∀ i j : Fin n, f i.val j.val = decide (G.Adj i j)) :
    make n f = board G := range_map fun i => range_map (eq i)

theorem make_read (G : SimpleGraph (Fin n)) :
    make n (read (board G)) = board G := make_eq G (read_board G)

def degree (n : ℕ) (B : Board) (i : ℕ) :=
  ((List.range n).map fun j => if read B i j then 1 else 0).sum

def digits (n : ℕ) (B : Board) := (List.range n).map (degree n B)

theorem digits_eq (G : SimpleGraph (Fin n)) :
    digits n (board G) = List.ofFn (degrees G) := by
  apply range_map
  intro i
  rw [degree,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range]
  apply Int.ofNat_inj.mp
  rw [degrees,← bit_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  simp [read_board,bit]

def sign (B : Board) (u v i : ℕ) : ℤ :=
  if i = u ∨ i = v then 0 else
    (if read B u i then 1 else 0) - (if read B v i then 1 else 0)

def prefixSum (n : ℕ) (B : Board) (u v k : ℕ) :=
  ((List.range n).map fun i => if i < k then sign B u v i else 0).sum

theorem prefixSum_eq (G : SimpleGraph (Fin n)) (u v : Fin n) (k : ℕ) :
    prefixSum n (board G) u.val v.val k = walk G u v k := by
  rw [prefixSum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Fin.sum_univ_eq_sum_range,walk]
  apply sum_congr rfl
  intro i _
  simp only [sign, Fin.val_inj, read_board, decide_eq_true_eq, increment, bit, away,
    ← not_or, ite_not]

def change (u v k i j : ℕ) :=
  if j < k ∧ j ≠ u ∧ j ≠ v then
    if i = u then v else if i = v then u else i
  else i

theorem change_eq (u v : Fin n) (k : ℕ) (i j : Fin n) :
    change u.val v.val k i.val j.val = (index u v k i j).val := by
  simp only [change,Ne,Fin.val_inj,index,away,Equiv.swap_apply_def]
  by_cases h : j.val < k ∧ ¬j = u ∧ ¬j = v
  · simp only [ite_eq_left h]
    split_ifs <;> rfl
  · simp only [ite_eq_right h]
    exact congrArg Fin.val (ite_eq_right h).symm

def swap (n : ℕ) (B : Board) (u v k : ℕ) :=
  make n fun i j => read B (change u v k i j) (change u v k j i)

theorem swap_eq (G : SimpleGraph (Fin n)) (u v : Fin n) (k : ℕ) :
    swap n (board G) u.val v.val k = board (reflect G u v k) := by
  apply make_eq
  intro i j
  rw [change_eq,change_eq,read_board]
  exact decide_eq_decide.mpr Iff.rfl

def crossing (n : ℕ) (B : Board) (u v : ℕ) (c : ℤ) :=
  first (n+1) fun k => prefixSum n B u v k = c

theorem crossing_eq (G : SimpleGraph (Fin n)) (u v : Fin n) (c : ℤ) :
    crossing n (board G) u.val v.val c = visit G u v c := by
  simp only [crossing,visit,first,prefixSum_eq]

def perform (n : ℕ) (back : Bool) (m : Move) (B : Board) :=
  if m.1 < n ∧ m.2.1 < n then
    let c := if back then -(m.2.2 : ℤ) else m.2.2
    swap n B m.1 m.2.1 (crossing n B m.1 m.2.1 c)
  else make n (read B)

theorem perform_eq (G : SimpleGraph (Fin n)) (back : Bool) (m : Move) :
    perform n back m (board G) = board (act back m G) := by
  rw [perform,act]
  split
  next h =>
    let u : Fin n := ⟨m.1,h.1⟩
    let v : Fin n := ⟨m.2.1,h.2⟩
    dsimp only
    rw [crossing_eq G u v, swap_eq G u v]
    rfl
  next => exact make_read G

end GraphCounting.Wilf.Degrees.Reflection.Machine
