module

public import GraphCounting.Wilf.DegreeRowTable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-! # Binary cost of the integer strip table

A state after any prefix contains one count for each number of
columns from zero through l. Every entry counts a subset of the
assignments to the rows seen so far, even for ragged input lists.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip.DP

open Turing.MultiTapeTM ComputableInPolyTime

/-- An entry has at most one bit more than the product of the row
and column limits. This also covers the empty assignment. -/
theorem state_bound (l : ℕ) (W : List (List Bool)) {a : ℕ} (rows : W.length ≤ a) :
    (encList encNat (state l W)).length ≤ (l+1) * (2 * (a*l+1) + 1) := by
  apply length_encList_le_mul encNat (state_length l W).le
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.getElem_of_mem hv
  have le : r ≤ l := Nat.le_of_lt_succ (by rwa [state_length] at hr)
  let pass (i : Fin W.length) (j : ℕ) := (W.getD i.val []).getD j false = true
  rw [encNat_apply,Nat.size_eq_bits_len,← List.getD_eq_getElem _ 0 hr,
    state_eq pass rfl (fun _ _ _ => Iff.rfl) le]
  have cap : W.length ^ r ≤ 2 ^ (a*l) := calc
    W.length ^ r ≤ (2^a)^r := Nat.pow_le_pow_left (rows.trans Nat.lt_two_pow_self.le) _
    _ = 2^(a*r) := (pow_mul _ _ _).symm
    _ ≤ 2^(a*l) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le)
  exact (Nat.size_le_size ((table_bound W.length pass r).trans cap)).trans Nat.size_pow.le

variable {X : Type} {src : X ↪ List Bool} {l r : X → ℕ}
  {W : X → List (List Bool)} {w : X → List Bool} {prior : X → List ℕ}

private theorem initial_time (hl : ComputableInPolyTime l src encUnary) :
    ComputableInPolyTime (fun x => initial (l x)) src (encList encNat) := by
  apply mapWithInput (range.comp (unary_add' hl (const 1)))
  exact ite_decide (unary_beq (snd src encUnary) (const 0)) (const 1) (const 0)

private theorem entry_time (hp : ComputableInPolyTime prior src (encList encNat))
    (hw : ComputableInPolyTime w src (encList encBool))
    (hr : ComputableInPolyTime r src encUnary) :
    ComputableInPolyTime (fun x => entry (prior x) (w x) (r x)) src encNat := by
  apply binary_sum.comp
  apply mapWithInput (range.comp (unary_add' hr (const 1)))
  have p := fst src encUnary
  have j := snd src encUnary
  have pass := listGetDWithInput (hw.comp p) j false
  have prev := listGetDWithInput (hp.comp p) (unary_sub' (hr.comp p) j) 0
  exact binary_mul' (binary_choose' (hr.comp p) j)
    (binary_mul' (pass.ite (const 1) (const 0)) prev)

private theorem advance_time (hl : ComputableInPolyTime l src encUnary)
    (hp : ComputableInPolyTime prior src (encList encNat))
    (hw : ComputableInPolyTime w src (encList encBool)) :
    ComputableInPolyTime (fun x => advance (l x) (prior x) (w x)) src (encList encNat) := by
  apply mapWithInput (range.comp (unary_add' hl (const 1)))
  have p := fst src encUnary
  exact entry_time (hp.comp p) (hw.comp p) (snd _ encUnary)

theorem state_time (hl : ComputableInPolyTime l src encUnary)
    (hW : ComputableInPolyTime W src (encList (encList encBool))) :
    ComputableInPolyTime (fun x => state (l x) (W x)) src (encList encNat) := by
  have bits := (hW.length_list'.polyBounded.mul hl.polyBounded).add (.const 1)
  have bound := (hl.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul bits).add (.const 1))
  have p := fst (encProd encUnary (encList encNat)) (encList encBool)
  apply foldlWith (step := advance) hl hW (initial_time hl)
    (advance_time p.fst' p.snd' (snd _ (encList encBool))) bound
  intro x i _
  exact state_bound _ _ (List.length_take_le' _ _)

theorem count_time (hl : ComputableInPolyTime l src encUnary)
    (hW : ComputableInPolyTime W src (encList (encList encBool))) :
    ComputableInPolyTime (fun x => count (l x) (W x)) src encNat :=
  listGetDWithInput (state_time hl hW) hl 0

end GraphCounting.Wilf.Insertion.Strip.DP
