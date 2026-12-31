module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Selecting an interval of consecutive primes by bounded search

The inputs are the required population `k`, the inverse relative width
`D` and a bound `Y`. Search both endpoints below `2Y`. For each possible
left endpoint first choose the greatest admissible right endpoint. A
second bounded search selects a successful left endpoint. Both searches
use the complete interval predicate, including the exact prime population.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Turing.MultiTapeTM ComputableInPolyTime

/-- All primes between the inclusive endpoints. -/
def primes (p q : ℕ) : List ℕ :=
  (List.range (q+1)).filter fun a => decide (p ≤ a) && decide a.Prime

theorem primes_nodup (p q : ℕ) : (primes p q).Nodup :=
  List.nodup_range.filter _

theorem primes_finset (p q : ℕ) :
    (primes p q).toFinset = (Finset.Icc p q).filter Nat.Prime := by
  ext a
  simp only [List.mem_toFinset, primes, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc]
  rw [Nat.lt_succ_iff]
  tauto

theorem primes_length (p q : ℕ) :
    (primes p q).length = ((Finset.Icc p q).filter Nat.Prime).card := by
  rw [← primes_finset, List.toFinset_card_of_nodup (primes_nodup p q)]

/-- The width constraint uses only unary multiplication and subtraction. -/
def fits (k D Y p q : ℕ) : Prop :=
  Y < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ D*(q-p) ≤ p ∧ (primes p q).length = k

instance (k D Y p q : ℕ) : Decidable (fits k D Y p q) := by
  unfold fits
  infer_instance

def rightAt (k D Y p : ℕ) : ℕ :=
  Nat.findGreatest (fits k D Y p) (2*Y)

def left (k D Y : ℕ) : ℕ :=
  Nat.findGreatest (fun p => fits k D Y p (rightAt k D Y p)) (2*Y)

def right (k D Y : ℕ) : ℕ := rightAt k D Y (left k D Y)

theorem spec {k D Y : ℕ} (h : ∃ p q, q ≤ 2*Y ∧ fits k D Y p q) :
    right k D Y ≤ 2*Y ∧ fits k D Y (left k D Y) (right k D Y) := by
  obtain ⟨p, q, hq, good⟩ := h
  have hr : fits k D Y p (rightAt k D Y p) := Nat.findGreatest_spec hq good
  refine ⟨Nat.findGreatest_le _, ?_⟩
  exact Nat.findGreatest_spec (P := fun n => fits k D Y n (rightAt k D Y n))
    (good.2.1.trans hq) hr

section Time

variable {X : Type} {src : X ↪ List Bool} {k D Y p q : X → ℕ}

@[fun_prop] theorem primes_poly (hp : ComputableInPolyTime p src encUnary)
    (hq : ComputableInPolyTime q src encUnary) :
    ComputableInPolyTime (fun x => primes (p x) (q x)) src (encList encUnary) := by
  unfold primes
  apply filterWithInput (range.comp (unary_add' hq (const 1)))
  exact bool_and' (unary_le.comp ((hp.comp (fst src encUnary)).prod (snd src encUnary)))
    (unary_decide_prime.comp (snd src encUnary))

@[fun_prop] theorem fits_poly (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime D src encUnary) (hy : ComputableInPolyTime Y src encUnary)
    (hp : ComputableInPolyTime p src encUnary) (hq : ComputableInPolyTime q src encUnary) :
    ComputableInPolyTime (fun x => decide (fits (k x) (D x) (Y x) (p x) (q x)))
      src encBool := by
  have eq (a b c e f : ℕ) : decide (fits a b c e f) =
      (decide (c < e) && decide (e ≤ f) && decide e.Prime && decide f.Prime &&
        decide (b*(f-e) ≤ e) && ((primes e f).length == a)) := by
    rw [Bool.eq_iff_iff]
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]
  simp_rw [eq]
  have low := unary_le.comp ((unary_add' hy (const 1)).prod hp)
  have interval := bool_and' low (unary_le.comp (hp.prod hq))
  have both := bool_and' (bool_and' interval (unary_decide_prime.comp hp))
    (unary_decide_prime.comp hq)
  have width := unary_le.comp ((unary_mul' hd (unary_sub' hq hp)).prod hp)
  have size := unary_beq (primes_poly hp hq).length_list' hk
  exact bool_and' (bool_and' both width) size

@[fun_prop] theorem rightAt_poly (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime D src encUnary) (hy : ComputableInPolyTime Y src encUnary)
    (hp : ComputableInPolyTime p src encUnary) :
    ComputableInPolyTime (fun x => rightAt (k x) (D x) (Y x) (p x)) src encUnary := by
  unfold rightAt
  apply findGreatest (unary_mul' (const 2) hy)
  have input := fst src encUnary
  exact fits_poly (hk.comp input) (hd.comp input) (hy.comp input) (hp.comp input) (snd src encUnary)

@[fun_prop] theorem left_poly (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime D src encUnary) (hy : ComputableInPolyTime Y src encUnary) :
    ComputableInPolyTime (fun x => left (k x) (D x) (Y x)) src encUnary := by
  unfold left
  apply findGreatest (unary_mul' (const 2) hy)
  have input := fst src encUnary
  have candidate := snd src encUnary
  have endpoint := rightAt_poly (hk.comp input) (hd.comp input) (hy.comp input) candidate
  exact fits_poly (hk.comp input) (hd.comp input) (hy.comp input) candidate endpoint

@[fun_prop] theorem right_poly (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime D src encUnary) (hy : ComputableInPolyTime Y src encUnary) :
    ComputableInPolyTime (fun x => right (k x) (D x) (Y x)) src encUnary :=
  rightAt_poly hk hd hy (left_poly hk hd hy)

end Time

end GraphCounting.Wilf.PrimeSearch
