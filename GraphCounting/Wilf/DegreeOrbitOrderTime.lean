module

public import GraphCounting.Wilf.DegreeOrbitOrder
public import GraphCounting.Wilf.DegreeReserveGuard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Recognizing first pairs from the permutation header

Both endpoints advance along the same number of steps. Each lookup
is capped at n to bound the unary state even for a malformed header.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def orbitStep (n : ℕ) (h : Header) (i : ℕ) : ℕ :=
  min n (h.1.getD i 0)

def orbitFirst (n : ℕ) (h : Header) (i j : ℕ) : Bool :=
  decide (i < j ∧ j < n) && (List.range (n*n)).all fun t =>
    let step := (orbitStep n h)^[t]
    decide (i*n+j ≤ pairIndex n (step i) (step j))

section Correctness

variable {n : ℕ} (b : Table.Sides n)

theorem orbitPower_eq (t : ℕ) (i : Fin n) :
    (orbitStep n (header b))^[t] i.val = ((Table.rep b.1 ^ t) i).val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply]
    let v := (Table.rep b.1 ^ t) i
    change min n ((List.ofFn fun j => (Table.rep b.1 j).val).getD v.val 0) =
      (Table.rep b.1 v).val
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact v.isLt), List.getElem_ofFn]
    exact min_eq_right (Table.rep b.1 v).isLt.le

theorem orbitFirst_iff {i j : Fin n} (lt : i < j) :
    orbitFirst n (header b) i.val j.val = true ↔
      orbitCode (pairClass (Table.rep b.1) i j lt.ne) = i.val*n + j.val := by
  rw [orbitFirst,Bool.and_eq_true,decide_eq_true_eq,and_iff_right ⟨lt,j.isLt⟩,
    List.all_eq_true, orbitCode_eq_iff lt]
  simp only [List.mem_range,decide_eq_true_eq,orbitPower_eq]

/-- A single scan over natural-number keys can enumerate the orbits.
The explicit range test in orbitFirst also rejects every key for n = 0. -/
theorem orbitFirst_key_iff (k : ℕ) :
    orbitFirst n (header b) (k / n) (k % n) = true ↔
      ∃ o : PairOrbit (Table.rep b.1), orbitCode o = k := by
  constructor
  · intro ok
    have valid := ok
    rw [orbitFirst,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨lt,hi⟩ := valid.1
    let i : Fin n := ⟨k / n,lt.trans hi⟩
    let j : Fin n := ⟨k % n,hi⟩
    have first := (orbitFirst_iff b (i := i) (j := j) lt).mp ok
    exact ⟨_,first.trans (by rw [Nat.mul_comm]; exact Nat.div_add_mod k n)⟩
  · rintro ⟨o,rfl⟩
    obtain ⟨i,j,lt,same,qi,rj⟩ := orbitCode_endpoints o
    rw [qi,rj,orbitFirst_iff b lt,same,← qi,← rj,Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm

end Correctness

variable {X : Type} {src : X ↪ List Bool} {n i j t : X → ℕ} {h : X → Header}

theorem orbitPower_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (ht : ComputableInPolyTime t src encUnary) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => (orbitStep (n x) (h x))^[t x] (i x)) src encUnary := by
  have p := fst src encUnary
  have next := listGetDWithInput (hh.fst'.comp p) (snd src encUnary) 0
  apply iterateWith (step := fun x => orbitStep (n x) (h x)) id' ht hi
    (unary_min' (hn.comp p) next) (hi.polyBounded_length.add hn.polyBounded)
  intro x k _
  cases k with
  | zero => exact Nat.le_add_right _ _
  | succ k =>
    rw [Function.iterate_succ_apply',encUnary_apply,List.length_replicate]
    exact (min_le_left _ _).trans (Nat.le_add_left _ _)

theorem orbitFirst_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => orbitFirst (n x) (h x) (i x) (j x)) src encBool := by
  refine bool_and' (decide_and (unary_lt' hi hj) (unary_lt' hj hn)) ?_
  apply allWithInput (range.comp (unary_mul' hn hn))
  have p := fst src encUnary
  have u := orbitPower_time (hn.comp p) (hh.comp p) (snd src encUnary) (hi.comp p)
  have v := orbitPower_time (hn.comp p) (hh.comp p) (snd src encUnary) (hj.comp p)
  exact unary_le' ((unary_add' (unary_mul' hi hn) hj).comp p)
    (unary_add' (unary_mul' (unary_min' u v) (hn.comp p)) (unary_max' u v))

end GraphCounting.Wilf.Degrees.Reserve.Machine
