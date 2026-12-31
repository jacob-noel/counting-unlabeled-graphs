module

public import GraphCounting.Wilf.InsertionStripEntropy
public import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # How many initial rows suffice (§12.1)

We work in integer bit lengths. Pairing the factors of a! gives the
capacity of a trial number of full blocks. The actual choice is the
least multiple satisfying (12.1) and leaving a nonempty middle.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion.Strip

variable {n k a s : ℕ}

/-- Pair each factor i+1 of the factorial with the factor a−i. -/
theorem factorial_square (a : ℕ) : a^a ≤ a.factorial^2 := by
  have h (i : ℕ) (hi : i ∈ range a) : a ≤ (i+1) * (a-1-i+1) := by
    have eq : i + (a-1-i) + 1 = a := by have := mem_range.mp hi; omega
    nlinarith only [eq, Nat.zero_le (i * (a-1-i))]
  have reflected := prod_range_reflect (fun i => i+1) a
  have le := prod_le_prod h
  rw [prod_mul_distrib,reflected,prod_const,card_range] at le
  rwa [Nat.factorial_eq_prod_range_add_one,sq]

/-- In bits, the factorial square provides a·⌊log₂ a⌋ per full block. -/
theorem sufficient (hn : 0 < n) (ha : 2 ≤ a) (multiple : a ∣ s)
    (h : 4*n*n.size ≤ s*(k/2)*(a.size-1)) :
    n.factorial * n^(n-1-s) ≤ a.factorial ^ (s/a * (k/2)) := by
  have top : n.factorial * n^(n-1-s) ≤ n^(2*n) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.factorial_le_pow n) (Nat.pow_le_pow_right hn (by omega))
  have low : 2^(a.size-1) ≤ a := Nat.lt_size.mp (by
    have := Nat.size_pos.mpr (by omega : 0 < a)
    omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ ≤ ((2^n.size)^(2*n))^2 :=
      Nat.pow_le_pow_left (top.trans (Nat.pow_le_pow_left (Nat.lt_size_self n).le _)) _
    _ = 2^(4*n*n.size) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ 2^(s*(k/2)*(a.size-1)) := Nat.pow_le_pow_right (by decide) h
    _ = (2^(a.size-1))^(s*(k/2)) := by rw [← pow_mul,mul_comm _ (a.size-1)]
    _ ≤ a^(s*(k/2)) := Nat.pow_le_pow_left low _
    _ = (a^a)^(s/a*(k/2)) := by rw [← pow_mul,← mul_assoc,Nat.mul_div_cancel' multiple]
    _ ≤ (a.factorial^2)^(s/a*(k/2)) := Nat.pow_le_pow_left (factorial_square _) _
    _ = _ := by rw [← pow_mul,mul_comm 2,pow_mul]

/-- The trial number of rows rounds a sufficient budget up to full blocks. -/
def trial (n a k : ℕ) : ℕ :=
  a * (4*n*n.size / (a*(k/2)*(a.size-1)) + 1)

theorem trial_bounds (hk : 2 ≤ k) (ha : 2 ≤ a) (ak : a*k ≤ n) :
    4*n*n.size ≤ trial n a k*(k/2)*(a.size-1) ∧
      trial n a k*k*(a.size-1) ≤ 15*n*n.size := by
  have size : 2 ≤ a.size := Nat.lt_size.mpr ha
  have pos : 0 < a*(k/2)*(a.size-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have up : a*(k/2)*(a.size-1) ≤ n*n.size := by
    have h : a ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans ak
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.div_le_self k 2)).trans ak)
      ((Nat.sub_le _ _).trans (Nat.size_le_size h))
  let d := a*(k/2)*(a.size-1)
  have eq : trial n a k*(k/2)*(a.size-1) = d*(4*n*n.size/d+1) := by
    unfold trial d
    ring
  refine ⟨eq.symm ▸ (Nat.lt_mul_div_succ (4*n*n.size) pos).le,?_⟩
  have bound : trial n a k*(k/2)*(a.size-1) ≤ 5*n*n.size := by
    rw [eq,Nat.mul_succ]
    have h : d ≤ n*n.size := up
    nlinarith only [h,Nat.mul_div_le (4*n*n.size) d]
  have le := Nat.mul_le_mul_right (a.size-1)
    (Nat.mul_le_mul_left (trial n a k) (show k ≤ 3*(k/2) by omega))
  nlinarith only [bound,le]

/-- The exact test (12.1), including the condition T ≥ 1. -/
def admits (n a k s : ℕ) :=
  s+2 ≤ n ∧ s%a = 0 ∧ n.factorial * n^(n-1-s) ≤ a.factorial ^ (s/a * (k/2))

instance (n a k s : ℕ) : Decidable (admits n a k s) := by unfold admits; infer_instance

/-- A failed search returns n, which fails the test. -/
def rows (n a k : ℕ) := n - Nat.findGreatest (fun i => admits n a k (n-i)) n

theorem least (h : admits n a k s) :
    IsLeast {s | admits n a k s} (rows n a k) := by
  have good {r : ℕ} (hr : admits n a k r) : admits n a k (n-(n-r)) := by
    rwa [Nat.sub_sub_self (show r ≤ n by have := hr.1; omega)]
  refine ⟨Nat.findGreatest_spec (P := fun i => admits n a k (n-i))
    (Nat.sub_le n s) (good h), ?_⟩
  intro r hr
  have hi := Nat.le_findGreatest (P := fun i => admits n a k (n-i)) (Nat.sub_le n r) (good hr)
  unfold rows
  omega

theorem block_bounds (mid : 2*k ≤ n-1) :
    blockSize n k * k ≤ n-1 ∧ 2*((blockSize n k-1)*k) ≤ n-1 := by
  have ha : 2 ≤ blockSize n k := block_lower
  rcases ha.eq_or_lt with h | h
  · rw [← h,show 2-1 = (1 : ℕ) by decide,one_mul]
    exact ⟨mid,mid⟩
  · have cubic := block_large h
    have big : 2 * blockSize n k ≤ (blockSize n k)^3 :=
      (Nat.mul_le_mul_right _ (show 2 ≤ blockSize n k ^ 2 from
        ha.trans (Nat.le_self_pow (by decide) _))).trans_eq (pow_succ _ 2).symm
    exact ⟨(Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)).trans cubic,
      by rw [← mul_assoc]; exact (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans big)).trans cubic⟩

/-- The integer form of log n ≤ 1+log k+3 log(a+1) used in (11.4). -/
theorem bits (hk : 0 < k) :
    n.size ≤ (k.size + 9) * ((blockSize n k).size-1) := by
  let a := blockSize n k
  have hi : n ≤ (a+1)^3*k := by
    have h : n-1 < (a+1)^3*k := block_cubic (n := n) hk
    omega
  have h : n.size ≤ 3*a.size + k.size := by
    rw [Nat.size_le, pow_add,mul_comm 3, pow_mul]
    apply hi.trans_lt
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (Nat.lt_size_self a) 3)
      (Nat.lt_size_self k) (by positivity)
  have size : 2 ≤ a.size := Nat.lt_size.mpr (block_lower (n := n) (k := k))
  change n.size ≤ (k.size+9)*(a.size-1)
  rw [add_mul  _ 9]
  have := Nat.le_mul_of_pos_right k.size (show 0 < a.size-1 by omega)
  omega

private theorem bits_sqrt (hk : 8 ≤ k.sqrt) : k.size ≤ k.sqrt := by
  have exp (r : ℕ) (hr : 8 ≤ r) : (r+1)^2 ≤ 2^r := by
    induction r,hr using Nat.le_induction with
    | base => decide
    | succ r hr ih => rw [pow_succ 2]; nlinarith
  exact Nat.size_le.mpr ((Nat.lt_succ_sqrt' k).trans_le (exp _ hk))

/-- Uniform smallness of the trial choice. The threshold for C is
independent of both the graph order and the set of allowed degrees. -/
theorem trial_small {C : ℕ} (hk : (30*C+10)^2 ≤ k) (mid : 2*k ≤ n-1) :
    C * trial n (blockSize n k) k < n := by
  have sqrt : 30*C+10 ≤ k.sqrt := Nat.le_sqrt'.mpr hk
  have large : 2 ≤ k := by nlinarith [Nat.sqrt_le k]
  have hn : 0 < n := by omega
  let a := blockSize n k
  let s := trial n a k
  have pos : 0 < a.size-1 := by
    have : 2 ≤ a.size := Nat.lt_size.mpr (block_lower (n := n) (k := k))
    omega
  have ak := (block_bounds mid).1.trans (Nat.sub_le _ _)
  have rate : s*k ≤ 15*n*(k.size+9) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc (15*n)]
    exact (trial_bounds large block_lower ak).2.trans
      (Nat.mul_le_mul_left _ (bits (by omega : 0 < k)))
  have gain : C * (15*(k.size+9)) < k := by
    have h := bits_sqrt (show 8 ≤ k.sqrt by omega)
    nlinarith [Nat.sqrt_le k]
  apply Nat.lt_of_mul_lt_mul_right
  calc
    C*s*k = C*(s*k) := mul_assoc _ _ _
    _ ≤ C*(15*n*(k.size+9)) := Nat.mul_le_mul_left _ rate
    _ = n*(C*(15*(k.size+9))) := by ring
    _ < n*k := Nat.mul_lt_mul_of_pos_left gain hn

/-- The least admissible reserve exists for all sufficiently large k.
It satisfies both the finite size requirement of §12.1 and the sharper
estimate s·k·⌊log₂ a⌋ ≤ 15 n·size(n). -/
theorem selected (hk : (130:ℕ)^2 ≤ k) (mid : 2*k ≤ n-1) :
    let a := blockSize n k
    let s := rows n a k
    IsLeast {r | admits n a k r} s ∧ 4*s ≤ n-1 ∧
      s*k*(a.size-1) ≤ 15*n*n.size := by
  let a := blockSize n k
  have small := trial_small (C := 4) hk mid
  have lower : 2 ≤ k := by omega
  have h := trial_bounds lower block_lower ((block_bounds mid).1.trans (Nat.sub_le _ _))
  have mult : a ∣ trial n a k := dvd_mul_right _ _
  have test : admits n a k (trial n a k) :=
    ⟨by change 4 * trial n a k < n at small; omega, Nat.mod_eq_zero_of_dvd mult,
      sufficient (by omega) block_lower mult h.1⟩
  have le := (least test).2 test
  refine ⟨least test,?_, (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k le)).trans h.2⟩
  change 4 * trial n a k < n at small
  change 4 * rows n a k ≤ n-1
  omega

end GraphCounting.Wilf.Degrees.Reserve
