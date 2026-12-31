module

public import GraphCounting.Wilf.DegreeReserveCapacity
public import GraphCounting.Wilf.DegreeLayoutParams
public import GraphCounting.Wilf.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Selection of the initial rows by a bounded computation

The exact test uses binary factorials and powers. The number of
candidate lengths and all exponents are unary. For sufficiently large
k, the chosen multiple satisfies the assumptions of the cyclic layout.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

section Uniform

variable {X : Type} {enc : X ↪ List Bool} {n a k s : X → ℕ}

theorem admits_poly (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun x => decide (admits (n x) (a x) (k x) (s x))) enc encBool := by
  have nonempty := unary_le' (unary_add' hs (const 2)) hn
  have full := decide_eq' (unary_mod' hs ha) (const 0)
  have T := unary_sub' (unary_sub' hn (const 1)) hs
  have demand := binary_mul' (binary_factorial.comp hn) (binary_pow' (unary_to_binary.comp hn) T)
  have groups := unary_mul' (unary_div' hs ha) (unary_div' hk (const 2))
  have capacity := binary_pow' (binary_factorial.comp ha) groups
  exact decide_and nonempty (decide_and full (binary_le' demand capacity))

theorem rows_poly (hn : ComputableInPolyTime n enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => rows (n x) (a x) (k x)) enc encUnary := by
  have input := fst enc encUnary
  have choice := unary_sub' (hn.comp input) (snd enc encUnary)
  exact unary_sub' hn (findGreatest hn (admits_poly (hn.comp input) (ha.comp input)
    (hk.comp input) choice))

theorem blockSize_poly (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => blockSize (n x) (k x)) enc encUnary := by
  have input := fst enc encUnary
  have cubic := (unary_pow 3).comp (snd enc encUnary)
  have test := unary_le' (unary_mul' cubic (hk.comp input)) (unary_sub' (hn.comp input) (const 1))
  exact unary_max.comp ((const 2).prod (findGreatest hn test))

end Uniform

variable {n k d : ℕ}

/-- The asymptotic statement s/n → 0 with an explicit uniform threshold. -/
theorem rows_small (C : ℕ) (hk : (30*(C+4)+10)^2 ≤ k) (mid : 2*k ≤ n-1) :
    C * rows n (blockSize n k) k < n := by
  let a := blockSize n k
  have trial_le : (C+4) * trial n a k < n := trial_small hk mid
  have small : 4 * trial n a k < n := (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans_lt trial_le
  have large : 2 ≤ k := by nlinarith
  have mult : a ∣ trial n a k := dvd_mul_right _ _
  have h := trial_bounds large block_lower ((block_bounds mid).1.trans (Nat.sub_le _ _))
  have test : admits n a k (trial n a k) :=
    ⟨by omega, Nat.mod_eq_zero_of_dvd mult,sufficient (by omega) block_lower mult h.1⟩
  exact (Nat.mul_le_mul (Nat.le_add_right C 4) ((least test).2 test)).trans_lt trial_le

theorem layout (hk : (130:ℕ)^2 ≤ k) (mid : 2*k ≤ n-1) (last : d < n)
    (low : d ≤ (n-1)/2 → d ≤ k) (parity : Even ((n-1)*k+d)) :
    let a := blockSize n k
    let s := rows n a k
    let T := n-1-s
    Layout.Params n s T a k d ∧ n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)) := by
  obtain ⟨least,small,_⟩ := selected hk mid
  obtain ⟨size,multiple,capacity⟩ := least.1
  exact ⟨⟨by omega,by omega,block_lower,Nat.dvd_of_mod_eq_zero multiple,
    small,mid,(block_bounds mid).2,last,low,parity⟩,capacity⟩

end GraphCounting.Wilf.Degrees.Reserve
