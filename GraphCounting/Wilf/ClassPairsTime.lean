module

public import GraphCounting.Wilf.ClassPairs
public import GraphCounting.Wilf.PrimeCount
public import GraphCounting.Wilf.PrimeLimits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search

/-! # Choosing the two class primes and reading their digits in polynomial time

The fixed number of classes bounds all exponents in the two marker primes.
Both primes, each marker and the common padding length are computed in
unary. The packed integer from which an interaction is read can stay binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset Cslib Turing.MultiTapeTM ComputableInPolyTime

open PrimeSearch.Doubling

/-- Within one search limit, take the first prime above n. If no
prime exists in the interval, the result is the composite endpoint. -/
def atLimit (n Y : ℕ) : ℕ :=
  Y - Nat.findGreatest (fun i => (Y-i).Prime) (Y-n-1)

private theorem atLimit_least {n Y : ℕ} (lt : n < Y) (prime : (atLimit n Y).Prime) :
    IsLeast {p : ℕ | p.Prime ∧ n < p} (atLimit n Y) := by
  let test (i : ℕ) := (Y-i).Prime
  have within : Nat.findGreatest test (Y-n-1) ≤ Y-n-1 := Nat.findGreatest_le _
  refine ⟨⟨prime,?_⟩,?_⟩
  · change n < Y - Nat.findGreatest test (Y-n-1)
    omega
  · rintro q ⟨hq, low⟩
    by_cases le : q ≤ Y
    · have hit : test (Y-q) := by unfold test; rwa [Nat.sub_sub_self le]
      have := Nat.le_findGreatest (by omega : Y-q ≤ Y-n-1) hit
      change Y - Nat.findGreatest test (Y-n-1) ≤ q
      omega
    · exact (Nat.sub_le _ _).trans (le_of_not_ge le)

/-- Search limits 2n, 4n, 8n, ... until a prime occurs. -/
def firstPrime (n : ℕ) : ℕ :=
  let i := Nat.findGreatest (fun i => (atLimit n (2*endpoint n i)).Prime) n.size
  atLimit n (2*endpoint n i)

/-- The central-binomial bound suffices to find the first prime. -/
theorem firstPrime_least {n : ℕ} (hn : 0 < n) :
    IsLeast {p : ℕ | p.Prime ∧ n < p} (firstPrime n) ∧ firstPrime n ≤ 2*n^2 := by
  obtain ⟨p,prime,lo,up⟩ := PrimeCount.above hn
  let Y := 2*endpoint n 0
  have final : 2*n^2 ≤ Y := by
    rw [show Y = 2*(n*2^n.size) by simp [Y,endpoint],sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_size_self n).le)
  have success : (atLimit n Y).Prime := by
    have le := up.trans final
    apply Nat.findGreatest_spec (P := fun i => (Y-i).Prime) (show Y-p ≤ Y-n-1 by omega)
    rwa [Nat.sub_sub_self le]
  let test (i : ℕ) := (atLimit n (2*endpoint n i)).Prime
  let i := Nat.findGreatest test n.size
  have lt : n < 2*endpoint n i := by have := (bounds n i).1; omega
  have least := atLimit_least lt (Nat.findGreatest_spec (P := test) (Nat.zero_le _) success)
  exact ⟨least, (least.2 ⟨prime,lo⟩).trans up⟩

/-- For the explicit exponent in §7, Bertrand's bound on this same
prime gives a smaller constant. -/
theorem firstPrime_spec {n : ℕ} (hn : 0 < n) :
    IsLeast {p : ℕ | p.Prime ∧ n < p} (firstPrime n) ∧ firstPrime n ≤ 2*n := by
  have least := (firstPrime_least hn).1
  obtain ⟨prime, lo, hi⟩ := bertrandPrime_spec hn.ne'
  have le : firstPrime n ≤ bertrandPrime n := least.2 ⟨prime,lo⟩
  exact ⟨least, le.trans hi⟩

/-- Common factor leaving room for the binary digit of each mass. -/
def scale (r B : ℕ) : ℕ := 4 * r * B^2

def rowPrime (r B : ℕ) : ℕ := firstPrime (scale r B ^ 2)
def columnPrime (r B : ℕ) : ℕ := firstPrime (rowPrime r B ^ (r+1))
def classMarker (r B : ℕ) := marker (r := r) (scale r B) (rowPrime r B) (columnPrime r B)
def period (r B : ℕ) := length (scale r B) (rowPrime r B) (columnPrime r B) r

variable {r B : ℕ}

theorem scale_pos (hr : 0 < r) (hB : 0 < B) : 0 < scale r B :=
  Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.pow_pos hB)

theorem rowPrime_spec (hr : 0 < r) (hB : 0 < B) :
    (rowPrime r B).Prime ∧ scale r B ^ 2 < rowPrime r B ∧
    rowPrime r B ≤ 2 * scale r B ^ 2 :=
  let h := firstPrime_spec (Nat.pow_pos (n := 2) (scale_pos hr hB))
  ⟨h.1.1.1, h.1.1.2, h.2⟩

theorem columnPrime_spec (hr : 0 < r) (hB : 0 < B) :
    (columnPrime r B).Prime ∧ rowPrime r B ^ (r+1) < columnPrime r B ∧
    columnPrime r B ≤ 2 * rowPrime r B ^ (r+1) :=
  let h := firstPrime_spec (Nat.pow_pos (n := r+1) (rowPrime_spec hr hB).1.pos)
  ⟨h.1.1.1, h.1.1.2, h.2⟩

theorem primes_lt (hr : 0 < r) (hB : 0 < B) : rowPrime r B < columnPrime r B :=
  (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans_lt (columnPrime_spec hr hB).2.1

private theorem sum_bound {S : Fin r → ℕ} (bounds : ∀ i, S i ≤ B) :
    ∑ i, S i ≤ scale r B := by
  calc
    _ ≤ ∑ _ : Fin r, B := sum_le_sum fun i _ => bounds i
    _ = r * B := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem totals_small (hr : 0 < r) (hB : 0 < B) {S : Fin r → ℕ}
    (bounds : ∀ i, S i ≤ B) : ∑ i, S i < rowPrime r B :=
  (sum_bound bounds).trans_lt ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt
    (rowPrime_spec hr hB).2.1)

theorem populations_small (hr : 0 < r) (hB : 0 < B) {K : Fin r → ℕ}
    (bounds : ∀ i, K i ≤ B) : scale r B * (∑ i, K i) < rowPrime r B := by
  apply lt_of_le_of_lt _ (rowPrime_spec hr hB).2.1
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (sum_bound bounds)

/-- Equation (4.4) needs a bound on each entry separately. -/
theorem interactions_small (hr : 0 < r) (hB : 0 < B)
    {s : Finset (Fin r × Fin r)} {A : Fin r × Fin r → ℕ}
    (bounds : ∀ a ∈ s, A a ≤ B^2) : ∀ a ∈ s, A a < rowPrime r B := by
  have side : B^2 ≤ scale r B := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hr)
  exact fun a ha => (bounds a ha).trans_lt <| side.trans_lt <|
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt (rowPrime_spec hr hB).2.1

/-- The total size of all requested parts is smaller than one padding cycle. -/
theorem volume_lt_period (hr : 0 < r) (hB : 0 < B) {S : Fin r → ℕ}
    (bounds : ∀ i, S i ≤ B) : volume (classMarker r B) S < period r B := by
  let p := rowPrime r B
  let q := columnPrime r B
  have hq : 0 < q := (columnPrime_spec hr hB).1.pos
  have top (i : Fin r) : classMarker r B i ≤ scale r B * q^r := by
    rw [classMarker, marker, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ q^i.val * q^(r-1-i.val) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (primes_lt hr hB).le _)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hq (by omega)
  calc
    _ ≤ ∑ i, scale r B * q^r * S i :=
      sum_le_sum fun i _ => Nat.mul_le_mul_right _ (top i)
    _ < scale r B * q^r * p^r := by
      rw [← mul_sum]
      exact Nat.mul_lt_mul_of_pos_left
        ((totals_small hr hB bounds).trans_le (Nat.le_self_pow hr.ne' _))
        (Nat.mul_pos (scale_pos hr hB) (Nat.pow_pos hq))
    _ = _ := by rw [period, length, mul_pow, Nat.mul_right_comm, Nat.mul_assoc]

/-- A bounded number of slots with the right total gcd weight determines
every population. No lower bound on the size of a slot is needed. -/
theorem class_populations {α : Type} [Fintype α] (hr : 0 < r) (hB : 0 < B)
    {K : Fin r → ℕ} (bounds : ∀ i, K i ≤ B)
    (x : α → ℕ) (cap : Fintype.card α ≤ ∑ i, K i)
    (target : ∑ t, Nat.gcd (period r B) (x t) = volume (classMarker r B) K) :
    Fintype.card α = ∑ i, K i ∧
      ∀ i, #{t | Nat.gcd (period r B) (x t) = classMarker r B i} = K i :=
  force_populations (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (scale_pos hr hB) K (populations_small hr hB bounds) (columnPrime_spec hr hB).2.1 x cap target

/-- An alternative list of totals cannot exploit carries into earlier classes. -/
theorem class_totals (hr : 0 < r) (hB : 0 < B) {S T : Fin r → ℕ}
    (bounds : ∀ i, S i ≤ B) (same : volume (classMarker r B) T = volume (classMarker r B) S) :
    T = S :=
  volume_unique (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (primes_lt hr hB) (scale_pos hr hB) (totals_small hr hB bounds) same

/-- The exact reading at the canonical primes and scale, from class-wise
bounds on each interaction. -/
theorem read_entry (hr : 0 < r) (hB : 0 < B)
    {s : Finset (Fin r × Fin r)} (upper : ∀ a ∈ s, a.1 ≤ a.2)
    {A : Fin r × Fin r → ℕ} (bounds : ∀ a ∈ s, A a ≤ B^2)
    {i j : Fin r} (h : (i,j) ∈ s) :
    read (rowPrime r B) (columnPrime r B)
      ((∑ a ∈ s, Nat.gcd (classMarker r B a.1) (classMarker r B a.2) * A a) / scale r B)
        i.val (r-1-j.val) = A (i,j) :=
  read_interaction (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (scale_pos hr hB) (columnPrime_spec hr hB).2.1 s upper A (interactions_small hr hB bounds) h

section Time

variable {Y : Type} {src : Y ↪ List Bool} {bound input : Y → ℕ}

private theorem atLimit_poly {limit : Y → ℕ} (hb : ComputableInPolyTime bound src encUnary)
    (top : ComputableInPolyTime limit src encUnary) :
    ComputableInPolyTime (fun y => atLimit (bound y) (limit y)) src encUnary := by
  have index := findGreatest (predicate := fun y i => (limit y-i).Prime)
    (unary_sub' (unary_sub' top hb) (const 1))
    (unary_decide_prime.comp (unary_sub' (top.comp (fst src encUnary)) (snd src encUnary)))
  exact unary_sub' top index

theorem firstPrime_poly (hb : ComputableInPolyTime bound src encUnary) :
    ComputableInPolyTime (fun y => firstPrime (bound y)) src encUnary := by
  have left := hb.comp (fst src encUnary)
  have top := unary_mul' (const 2) (endpoint_poly left (snd src encUnary))
  have index := findGreatest
    (predicate := fun y i => (atLimit (bound y) (2*endpoint (bound y) i)).Prime)
    (binary_size.comp (unary_to_binary.comp hb))
    (unary_decide_prime.comp (atLimit_poly left top))
  exact atLimit_poly hb (unary_mul' (const 2) (endpoint_poly hb index))

theorem scale_poly (r : ℕ) (hb : ComputableInPolyTime bound src encUnary) :
    ComputableInPolyTime (fun y => scale r (bound y)) src encUnary :=
  unary_mul' (const _) ((unary_pow 2).comp hb)

theorem rowPrime_poly (r : ℕ) (hb : ComputableInPolyTime bound src encUnary) :
    ComputableInPolyTime (fun y => rowPrime r (bound y)) src encUnary :=
  firstPrime_poly ((unary_pow 2).comp (scale_poly r hb))

theorem columnPrime_poly (r : ℕ) (hb : ComputableInPolyTime bound src encUnary) :
    ComputableInPolyTime (fun y => columnPrime r (bound y)) src encUnary :=
  firstPrime_poly ((unary_pow (r+1)).comp (rowPrime_poly r hb))

theorem classMarker_poly (hb : ComputableInPolyTime bound src encUnary) (i : Fin r) :
    ComputableInPolyTime (fun y => classMarker r (bound y) i) src encUnary :=
  unary_mul' (unary_mul' (scale_poly r hb) ((unary_pow i.val).comp (rowPrime_poly r hb)))
    ((unary_pow (r-1-i.val)).comp (columnPrime_poly r hb))

theorem period_poly (r : ℕ) (hb : ComputableInPolyTime bound src encUnary) :
    ComputableInPolyTime (fun y => period r (bound y)) src encUnary :=
  unary_mul' (scale_poly r hb)
    ((unary_pow r).comp (unary_mul' (rowPrime_poly r hb) (columnPrime_poly r hb)))

theorem read_entry_poly (hb : ComputableInPolyTime bound src encUnary)
    (hi : ComputableInPolyTime input src encNat) (i j : Fin r) :
    ComputableInPolyTime (fun y => read (rowPrime r (bound y)) (columnPrime r (bound y))
      (input y / scale r (bound y)) i.val (r-1-j.val)) src encNat := by
  have hp := rowPrime_poly r hb
  have hq := columnPrime_poly r hb
  have scaled := binary_div' hi (unary_to_binary.comp (scale_poly r hb))
  have row := binary_mod' (binary_div' scaled
    (unary_to_binary.comp ((unary_pow (r-1-j.val)).comp hq))) (unary_to_binary.comp hq)
  exact binary_mod' (binary_div' row (unary_to_binary.comp ((unary_pow i.val).comp hp)))
    (unary_to_binary.comp hp)

end Time
end GraphCounting.Wilf.Markers.ClassPairs
