module

public import GraphCounting.Counting
import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search

/-! # The unary pairing in §1.2

The diagonal containing the input is found by a bounded search. This
gives direct time bounds for both changes of representation.
-/

@[expose] public section

namespace GraphCounting.Wilf.UnaryPair

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

def start (j : ℕ) := (j+1).choose 2

def pack (p : ℕ × ℕ) := start (p.1 + p.2) + p.2

def diagonal (x : ℕ) := Nat.findGreatest (fun j => start j ≤ x) x

def unpack (x : ℕ) : ℕ × ℕ :=
  let j := diagonal x
  let b := x - start j
  (j-b, b)

theorem start_next (j : ℕ) : start (j+1) = j+1 + start j := by
  unfold start
  rw [Nat.choose_succ_succ (j+1) 1, Nat.choose_one_right]

theorem strict : StrictMono start :=
  strictMono_nat_of_lt_succ fun i => by rw [start_next]; omega

theorem interval (x : ℕ) : start (diagonal x) ≤ x ∧ x < start (diagonal x + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun j => start j ≤ x) (Nat.zero_le x)
    (by simp [start]), ?_⟩
  by_contra! h
  have le := Nat.le_findGreatest (P := fun j => start j ≤ x)
    ((strict.id_le _).trans h) h
  change diagonal x + 1 ≤ diagonal x at le
  omega

@[simp] theorem unpack_pack (p : ℕ × ℕ) : unpack (pack p) = p := by
  obtain ⟨a,b⟩ := p
  have h := interval (pack (a,b))
  have diag : diagonal (pack (a,b)) = a+b := by
    have lo := strict.lt_iff_lt.mp
      (lt_of_le_of_lt (Nat.le_add_right (start (a+b)) b) h.2)
    have hi := strict.lt_iff_lt.mp (lt_of_le_of_lt h.1
      (show pack (a,b) < start (a+b+1) by rw [start_next]; simp [pack]; omega))
    omega
  unfold unpack; rw [diag]; simp [pack]

@[simp] theorem pack_unpack (x : ℕ) : pack (unpack x) = x := by
  obtain ⟨lo,hi⟩ := interval x
  rw [start_next] at hi
  have bound : x-start (diagonal x) ≤ diagonal x := by omega
  simp only [unpack, pack, Nat.sub_add_cancel bound, Nat.add_sub_of_le lo]

theorem start_poly : ComputableInPolyTime start encUnary encUnary := by
  unfold start; simp only [Nat.choose_two_right]
  exact unary_div' (unary_mul' (unary_add' id' (const 1))
    (unary_sub' (unary_add' id' (const 1)) (const 1))) (const 2)

theorem pack_poly : ComputableInPolyTime pack (encProd encUnary encUnary) encUnary :=
  unary_add' (start_poly.comp unary_add) (snd _ _)

theorem unpack_poly : ComputableInPolyTime unpack encUnary (encProd encUnary encUnary) := by
  have hj : ComputableInPolyTime diagonal encUnary encUnary := by
    unfold diagonal
    apply ComputableInPolyTime.findGreatest id'
    exact unary_le' (start_poly.comp (snd _ _)) (fst _ _)
  have hb := unary_sub' id' (start_poly.comp hj)
  exact (unary_sub' hj hb).prod hb

theorem unary_count {f : ℕ × ℕ → ℕ} (h : f ∈ SharpP (encProd encUnary encUnary)) :
    f ∘ unpack ∈ SharpP₁ :=
  SharpP.comp_mem h unpack_poly

end GraphCounting.Wilf.UnaryPair
