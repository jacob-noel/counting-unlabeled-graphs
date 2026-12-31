module

public import GraphCounting.Wilf.PrimeDoubling
public import GraphCounting.Wilf.ProductLayers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.Ring

/-!
# The prime labels and their product layers

The interval has exactly `n` primes and relative width at most
`1/(1000*n^8)`. All smaller primes and all products of a fixed number
of distinct active primes are available as duplicate-free unary lists.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Turing.MultiTapeTM ComputableInPolyTime

def threshold (n : ℕ) : ℕ :=
  Doubling.endpoint (precision n) (Doubling.index n (precision n))

def P (n : ℕ) : ℕ := left n (precision n) (threshold n)

def Q (n : ℕ) : ℕ := right n (precision n) (threshold n)

def lower (n : ℕ) : List ℕ :=
  (List.range (P n)).filter fun p => decide p.Prime

def active (n : ℕ) : List ℕ := primes (P n) (Q n)

def layer (j n : ℕ) : List ℕ := products j (Q n) (active n)

theorem search_spec {n : ℕ} (hn : 0 < n) :
    Q n ≤ 2*threshold n ∧ fits n (precision n) (threshold n) (P n) (Q n) := by
  exact ⟨Nat.findGreatest_le _, Doubling.success hn⟩

/-- The largest selected prime is at most 4,000,000 n^16. -/
theorem Q_bound {n : ℕ} (hn : 0 < n) : Q n ≤ 4000000 * n^16 := by
  calc
    _ ≤ 2*threshold n := (search_spec hn).1
    _ ≤ 2*(2*(precision n)^2) := Nat.mul_le_mul_left _ (Doubling.bounds _ _).2
    _ = _ := by unfold precision; ring

theorem interval_spec {n : ℕ} (hn : 0 < n) :
    precision n < P n ∧ P n ≤ Q n ∧ (P n).Prime ∧ (Q n).Prime ∧
      precision n * (Q n-P n) ≤ P n ∧ ((Finset.Icc (P n) (Q n)).filter Nat.Prime).card = n := by
  have bound : precision n ≤ threshold n := (Doubling.bounds _ _).1
  obtain ⟨yp,pq,hp,hq,hwidth,card⟩ := (search_spec hn).2
  exact ⟨bound.trans_lt yp,pq,hp,hq,hwidth,(primes_length _ _).symm.trans card⟩

theorem lower_nodup (n : ℕ) : (lower n).Nodup := List.nodup_range.filter _

theorem active_nodup (n : ℕ) : (active n).Nodup := primes_nodup _ _

theorem layer_nodup (j n : ℕ) : (layer j n).Nodup := products_nodup _ _ _

theorem lower_finset (n : ℕ) :
    (lower n).toFinset = (Finset.range (P n)).filter Nat.Prime := by
  ext p
  simp [lower]

theorem active_finset (n : ℕ) :
    (active n).toFinset = (Finset.Icc (P n) (Q n)).filter Nat.Prime :=
  primes_finset _ _

theorem active_length {n : ℕ} (hn : 0 < n) : (active n).length = n :=
  (search_spec hn).2.2.2.2.2.2

theorem layer_finset (j n : ℕ) :
    (layer j n).toFinset =
      ((active n).toFinset.powersetCard j).image (fun s => ∏ p ∈ s, p) := by
  apply products_finset
  intro p hp
  have h := List.mem_toFinset.mpr hp
  rw [active_finset] at h
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ}

@[fun_prop] theorem precision_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => precision (n x)) src encUnary :=
  unary_mul' (const 1000) ((unary_pow 8).comp hn)

@[fun_prop] theorem threshold_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => threshold (n x)) src encUnary :=
  Doubling.endpoint_poly (precision_poly hn) (Doubling.index_poly hn (precision_poly hn))

@[fun_prop] theorem P_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => P (n x)) src encUnary :=
  left_poly hn (precision_poly hn) (threshold_poly hn)

@[fun_prop] theorem Q_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => Q (n x)) src encUnary :=
  right_poly hn (precision_poly hn) (threshold_poly hn)

@[fun_prop] theorem lower_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => lower (n x)) src (encList encUnary) := by
  unfold lower
  apply filterWithInput (range.comp (P_poly hn))
  exact unary_decide_prime.comp (snd src encUnary)

@[fun_prop] theorem active_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => active (n x)) src (encList encUnary) :=
  primes_poly (P_poly hn) (Q_poly hn)

@[fun_prop] theorem layer_poly (j : ℕ) (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => layer j (n x)) src (encList encUnary) :=
  products_poly j (Q_poly hn) (active_poly hn)

end Time
end GraphCounting.Wilf.PrimeSearch
