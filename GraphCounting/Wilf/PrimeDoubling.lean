module

public import GraphCounting.Wilf.PrimeInterval
public import GraphCounting.Wilf.PrimeSearch
public import GraphCounting.Wilf.PrimeLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Doubling the search interval in §5

With D = 1000 n^8 we search (D,2D], (2D,4D], ... . The central-binomial
estimate gives more than n primes per narrow piece on average, across
the bands from 2D to 2D·2^size(D). The search therefore ends by 4D².
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Turing.MultiTapeTM ComputableInPolyTime

def precision (n : ℕ) : ℕ := 1000 * n^8

namespace Doubling

variable {n y : ℕ}

private theorem bits (hn : 0 < n) (hy : y ≤ 2*(precision n)^2) :
    2*y ≤ 2^(40*n) := by
  calc
    _ ≤ 4 * (1000 * n^8)^2 := by unfold precision at hy; omega
    _ ≤ 4 * (2^10 * (2^n)^8)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _)
    _ = 2^(2 + (10+n*8)*2) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The last limit is at least 2D², while the number of narrow pieces
is D times the number of dyadic intervals, at most 20nD. -/
private theorem budget (hn : 0 < n) :
    let D := precision n
    40*n * (2 + (2*D + D.size*(n*D))) < 2*(D*2^D.size) := by
  let D := precision n
  have bands : D.size ≤ 20*n := by
    rw [Nat.size_le]
    calc
      _ ≤ 2^10 * (2^n)^8 :=
        Nat.mul_le_mul (by decide : 1000 ≤ 2^10) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(10+n*8) := by rw [← pow_mul,← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  have big : 960*n^3 ≤ D :=
    Nat.mul_le_mul (by decide : 960 ≤ 1000) (Nat.pow_le_pow_right hn (by decide : 3 ≤ 8))
  have pos : 0 < D := Nat.mul_pos (by decide : 0 < 1000) (Nat.pow_pos hn)
  have pieces : 2 + (2*D + D.size*(n*D)) ≤ 24*n^2*D := by
    have := Nat.mul_le_mul_right (n*D) bands
    have := Nat.le_mul_of_pos_left D (Nat.pow_pos (n := 2) hn)
    nlinarith
  calc
    _ ≤ 40*n * (24*n^2*D) := Nat.mul_le_mul_left _ pieces
    _ = 960*n^3*D := by ring
    _ ≤ D*D := Nat.mul_le_mul_right _ big
    _ < D*2^D.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self D) pos
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)

/-- Test the interval associated to a single search limit. -/
def succeeds (n D i : ℕ) : Prop :=
  let y := endpoint D i
  fits n D y (left n D y) (right n D y)

instance (n D i : ℕ) : Decidable (succeeds n D i) := by
  unfold succeeds
  infer_instance

def index (n D : ℕ) := Nat.findGreatest (succeeds n D) D.size

theorem success (hn : 0 < n) : succeeds n (precision n) (index n (precision n)) := by
  let D := precision n
  have pos : 0 < D := Nat.mul_pos (by decide : 0 < 1000) (Nat.pow_pos hn)
  have size : 2 * (D*2^D.size) ≤ 2^(40*n) := by
    simpa only [endpoint, Nat.sub_zero] using bits hn (bounds D 0).2
  obtain ⟨i,lt,p,q,yp,pq,qy,hp,hq,width,card⟩ :=
    short_prime_interval hn pos pos size (budget hn)
  let j := D.size - (i+1)
  have eq : endpoint D j = 2*D * 2^i := by
    rw [endpoint, show D.size - j = i+1 by omega, pow_succ',mul_left_comm,← mul_assoc]
  apply Nat.findGreatest_spec (Nat.sub_le D.size (i+1))
  change fits n D (endpoint D j) (left n D (endpoint D j)) (right n D (endpoint D j))
  rw [eq]
  exact (spec (k := n) (D := D) (Y := 2*D * 2^i)
    ⟨p,q,qy,yp,pq,hp,hq,width,(primes_length p q).trans card⟩).2

section Time

variable {X : Type} {src : X ↪ List Bool} {d k : X → ℕ}

theorem index_poly (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => index (k x) (d x)) src encUnary := by
  apply findGreatest (binary_size.comp (unary_to_binary.comp hd))
  have input := fst src encUnary
  have k' := hk.comp input
  have d' := hd.comp input
  have y := endpoint_poly d' (snd src encUnary)
  exact fits_poly k' d' y (left_poly k' d' y) (right_poly k' d' y)

end Time
end Doubling
end GraphCounting.Wilf.PrimeSearch
