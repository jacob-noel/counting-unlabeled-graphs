module

public import GraphCounting.Wilf.FourierReduction
public import GraphCounting.Wilf.ClassPairsTime
public import GraphCounting.Wilf.LocalDivisionEvaluateTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-! # Choosing the grid and implementing its coefficient ring

Orders zero and one use the finite verifier. The arithmetic machine is
total on unary inputs by rounding its order argument up to two.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Turing.MultiTapeTM ComputableInPolyTime LocalDivision
open Markers.ClassPairs

def N (m : ℕ) := max 2 m
def D (m : ℕ) := degreeCap (N m)
def H (m : ℕ) := firstPrime (D m + 2*N m)

theorem lower (m : ℕ) : 2 ≤ N m := le_max_left _ _
theorem actual {m : ℕ} (hm : 2 ≤ m) : N m = m := max_eq_right hm

theorem grid_spec (m : ℕ) : (H m).Prime ∧ D m + 2*N m < H m ∧ H m < 2*(D m + 2*N m) := by
  have := lower m
  obtain ⟨⟨⟨prime,lt⟩,_⟩,le⟩ := firstPrime_spec (show 0 < D m + 2*N m by omega)
  refine ⟨prime, lt, lt_of_le_of_ne le ?_⟩
  intro e
  change (H m).Prime at prime
  rw [e] at prime
  exact (Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) (b := D m + 2*N m) (by omega)) prime

instance grid_prime (m : ℕ) : Fact (H m).Prime := ⟨(grid_spec m).1⟩

theorem wide (m : ℕ) : degreeCap (N m) + 2*N m < H m := (grid_spec m).2.1

theorem large (m : ℕ) : N m < H m := by have := wide m; omega

theorem order_time : ComputableInPolyTime N encUnary encUnary :=
  unary_max.comp ((const 2).prod id')

theorem degree_time : ComputableInPolyTime D encUnary encUnary := by
  have eq : D = fun x => N x * (N x-1) := funext fun _ => Nat.two_mul_choose_two _
  rw [eq]
  exact unary_mul' order_time (unary_sub' order_time (const 1))

theorem grid_time : ComputableInPolyTime H encUnary encUnary :=
  firstPrime_poly (unary_add' degree_time (unary_mul' (const 2) order_time))

theorem factorial_time :
    ComputableInPolyTime (fun m => (N m).factorial) encUnary encNat :=
  binary_factorial.comp order_time

abbrev Scalar (m : ℕ) := Base (N m) (H m)
abbrev Value (m : ℕ) := Series (N m) (H m)
abbrev Word := List (List ℕ)
abbrev encWord := encList (encList encNat)

instance nonzero (m : ℕ) : NeZero (N m).factorial := ⟨(Nat.factorial_pos _).ne'⟩

instance nontrivial_residue (m : ℕ) : Nontrivial (ZMod (N m).factorial) :=
  ZMod.nontrivial_iff.mpr (ne_of_gt ((lower m).trans (Nat.self_le_factorial _)))

instance nontrivial_scalar (m : ℕ) : Nontrivial (Scalar m) :=
  ring_nontrivial _ _

def baseCodec : Codec encUnary Scalar (encList encNat) :=
  (cyclotomic factorial_time grid_time).extend

def codec : Codec encUnary Value encWord :=
  (truncation baseCodec degree_time).extend

end GraphCounting.Wilf.Fourier.Machine
