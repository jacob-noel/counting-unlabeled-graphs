module

public import GraphCounting.Wilf.MarkerClasses
public import GraphCounting.Wilf.TwoBases
import Mathlib.Tactic.Ring

/-! # Two primes for all pairs of cycle classes

Class indices start at zero. The marker at index i has p-exponent i
and q-exponent r − 1 − i, apart from the common factor L. Taking a gcd
selects the first index from the left and the second from the right.
The same two successive digit readings distinguish both the classes of
individual parts and the interactions between classes.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset

variable {α : Type} {p q r L : ℕ}

/-- Split off the constant term. Every other exponent drops by one. -/
private theorem split_digit (s : Finset α) (a c : α → ℕ) (p : ℕ) :
    (∑ x ∈ s, p ^ a x * c x) =
      (∑ x ∈ s with a x = 0, c x) + p * ∑ x ∈ s with a x ≠ 0, p ^ (a x - 1) * c x := by
  rw [← sum_filter_add_sum_filter_not s (fun x => a x = 0), mul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2, pow_zero, one_mul]
  · refine sum_congr rfl fun x hx => ?_
    have := (mem_filter.mp hx).2
    rw [← Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]

/-- One digit collects all terms of a specified degree, provided the
total coefficient mass is smaller than the base. -/
theorem read_digit (s : Finset α) (a c : α → ℕ) (small : ∑ x ∈ s, c x < p) (i : ℕ) :
    ((∑ x ∈ s, p ^ a x * c x) / p ^ i) % p = ∑ x ∈ s with a x = i, c x := by
  induction i generalizing s a with
  | zero =>
    rw [pow_zero, Nat.div_one, split_digit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((sum_le_sum_of_subset (filter_subset _ _)).trans_lt small)
  | succ i ih =>
    have low : ∑ x ∈ s with a x = 0, c x < p :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_lt small
    have rest : ∑ x ∈ s with a x ≠ 0, c x < p :=
      (sum_le_sum_of_subset (filter_subset _ _)).trans_lt small
    rw [split_digit, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt low, zero_add]
    rw [ih _ _ rest]
    refine sum_congr ?_ fun _ _ => rfl
    rw [filter_filter]
    exact filter_congr fun x _ => by omega

/-- For the population test all coefficients together sum to less
than p. In particular each individual cell meets the digit bound. -/
theorem read_grid (s : Finset α) (a b c : α → ℕ) (small : ∑ x ∈ s, c x < p)
    (loc : ∀ x ∈ s, a x ≤ r ∧ b x ≤ r) (space : p ^ (r+1) < q)
    {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) :
    read p q (∑ x ∈ s, q ^ b x * (p ^ a x * c x)) i j =
    ∑ x ∈ s with (a x, b x) = (i, j), c x :=
  read_square s a b c loc
    (fun _ _ => (sum_le_sum_of_subset (filter_subset _ _)).trans_lt small) space hi hj

/-- The marker and the common length of the padding cycles. -/
def marker (L p q : ℕ) (i : Fin r) : ℕ := L * p ^ i.val * q ^ (r - 1 - i.val)

def length (L p q r : ℕ) : ℕ := L * (p*q)^r

private theorem small_coprime (hp : p.Prime) {x : ℕ} (hx : 0 < x) (bound : x < p) :
    Nat.Coprime p x :=
  hp.coprime_iff_not_dvd.mpr fun h => bound.not_ge (Nat.le_of_dvd hx h)

/-- Each positive quotient below p gives exactly its own class marker. -/
theorem gcd_length (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (L : ℕ) (i : Fin r) {x : ℕ} (hx : 0 < x) (bound : x < p) :
    Nat.gcd (length L p q r) (marker L p q i * x) = marker L p q i := by
  have h : length L p q r = marker L p q i * (p ^ (r - i.val) * q ^ (i.val+1)) := by
    rw [length, marker, mul_pow]
    have hi : i.val + (r-i.val) = r := by omega
    have hj : (r-1-i.val)+(i.val+1) = r := by omega
    calc
      _ = L * (p ^ i.val * p ^ (r-i.val)) * (q ^ (r-1-i.val) * q ^ (i.val+1)) := by
        rw [← pow_add, ← pow_add, hi, hj, Nat.mul_assoc]
      _ = _ := by ring
  rw [h, Nat.gcd_mul_left,
    (((small_coprime hp hx bound).pow_left _).mul_left
      ((small_coprime hq hx (bound.trans pq)).pow_left _)).gcd_eq_one, mul_one]

/-- Within one class or across two classes, scaling multiplies each
gcd by the power product indexed by the two endpoints. -/
theorem gcd_scaled (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (L : ℕ) {i j : Fin r} (hij : i ≤ j) {x y : ℕ}
    (hx : 0 < x) (hxp : x < p) (hy : 0 < y) (hyp : y < p) :
    Nat.gcd (marker L p q i * x) (marker L p q j * y) =
      L * p ^ i.val * q ^ (r-1-j.val) * Nat.gcd x y := by
  let w := L * p ^ i.val * q ^ (r-1-j.val)
  have hi : marker L p q i = w * q ^ (j.val-i.val) := by
    unfold marker w
    rw [Nat.mul_assoc _ (q ^ _) (q ^ _), ← pow_add,
        show r-1-j.val + (j.val-i.val) = r-1-i.val by omega]
  have hj : marker L p q j = w * p ^ (j.val-i.val) := by
    unfold marker w
    rw [Nat.mul_right_comm _ (q ^ _) (p ^ _), Nat.mul_assoc L (p ^ _) (p ^ _),
        ← pow_add, Nat.add_sub_of_le hij]
  have prime := (Nat.coprime_primes hq hp).mpr pq.ne'
  rw [hi, hj, Nat.mul_assoc w, Nat.mul_assoc w, Nat.gcd_mul_left,
      (((prime.pow_right _).mul_right (small_coprime hq hy (hyp.trans pq))).pow_left _).gcd_mul_left_cancel,
      ((small_coprime hp hx hxp).pow_left _).gcd_mul_left_cancel_right]

theorem gcd_marker (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (L : ℕ) {i j : Fin r} (hij : i ≤ j) :
    Nat.gcd (marker L p q i) (marker L p q j) = L * p ^ i.val * q ^ (r-1-j.val) := by
  simpa using gcd_scaled hp hq pq L hij (by decide : 0 < 1) hp.one_lt
    (by decide : 0 < 1) hp.one_lt

private theorem marker_anti (pq : p ≤ q) (L : ℕ) {i j : Fin r} (h : i ≤ j) :
    marker L p q j ≤ marker L p q i := by
  have hp : p ^ j.val = p ^ i.val * p ^ (j.val-i.val) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hq : q ^ (r-1-i.val) = q ^ (r-1-j.val) * q ^ (j.val-i.val) := by
    rw [← pow_add, show r-1-j.val + (j.val-i.val) = r-1-i.val by omega]
  rw [marker, marker, hp, hq, ← Nat.mul_assoc L, Nat.mul_right_comm _ (p ^ (j.val-i.val)),
    ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq _)

/-- In a set of indices starting with i, reduction modulo the next power
of p removes all terms after i. -/
private theorem first_term (s : Finset (Fin r)) {i : Fin r} (hi : i ∈ s)
    (least : ∀ j ∈ s, i ≤ j) (L p q : ℕ) (A : Fin r → ℕ) :
    (∑ j ∈ s, marker L p q j * A j) ≡ marker L p q i * A i [MOD L * p ^ i.val * p] := by
  classical
  rw [← add_sum_erase _ _ hi]
  have tail : L * p ^ i.val * p ∣ ∑ j ∈ s.erase i, marker L p q j * A j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have h := least j hmem
    rw [marker, Nat.mul_assoc L, ← pow_succ]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  simpa using (Nat.ModEq.refl (n := L * p ^ i.val * p)
    (marker L p q i * A i)).add (Nat.modEq_zero_iff_dvd.mpr tail)

/-- The weighted volume forces every class total, even if only the
prescribed totals are known to be small. -/
theorem volume_unique (hp : p.Prime) (hq : q.Prime) (pq : p < q) (hL : 0 < L)
    {S T : Fin r → ℕ} (small : ∑ i, S i < p)
    (same : volume (marker L p q) T = volume (marker L p q) S) : T = S := by
  classical
  let s := univ.filter fun j => T j ≠ S j
  by_contra hne
  have ne : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i, hi, least⟩ := exists_min_image s id ne
  change ∀ j ∈ s, i ≤ j at least
  let w : Fin r → ℕ := marker L p q
  have rest : (∑ j ∈ s, w j * T j) = ∑ j ∈ s, w j * S j := by
    have agree : (∑ j with ¬T j ≠ S j, w j * T j) = ∑ j with ¬T j ≠ S j, w j * S j :=
      sum_congr rfl fun j hj => by rw [not_not.mp (mem_filter.mp hj).2]
    apply Nat.add_right_cancel (m := ∑ j with ¬T j ≠ S j, w j * T j)
    refine (sum_filter_add_sum_filter_not _ _ _).trans (same.trans ?_)
    rw [agree]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hw : 0 < w i := Nat.mul_pos (Nat.mul_pos hL (Nat.pow_pos hp.pos)) (Nat.pow_pos hq.pos)
  have ht : T i < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := w i)
    calc
      _ ≤ ∑ j ∈ s, w j * T j := single_le_sum (f := fun j => w j * T j)
        (fun _ _ => Nat.zero_le _) hi
      _ = ∑ j ∈ s, w j * S j := rest
      _ ≤ ∑ j ∈ s, w i * S j :=
        sum_le_sum fun j hj => Nat.mul_le_mul_right _ (marker_anti pq.le L (least j hj))
      _ < _ := by
        rw [← mul_sum]
        exact Nat.mul_lt_mul_of_pos_left ((sum_le_sum_of_subset (subset_univ s)).trans_lt small) hw
  have hs := (single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt small
  apply (mem_filter.mp hi).2
  have modEq := (first_term s hi least L p q T).symm.trans
    ((congrArg (· % (L * p ^ i.val * p)) rest).trans (first_term s hi least L p q S))
  rw [marker, Nat.mul_assoc (L * p ^ i.val), Nat.mul_assoc (L * p ^ i.val) (q ^ _)] at modEq
  have cancel := Nat.ModEq.mul_left_cancel' (Nat.mul_pos hL (Nat.pow_pos hp.pos)).ne' modEq
  exact (Nat.ModEq.cancel_left_of_coprime
    ((((Nat.coprime_primes hp hq).mpr pq.ne).pow_right _).gcd_eq_one) cancel).eq_of_lt_of_lt ht hs

/-- Every divisor of the padding length occupies one cell of the grid. -/
private theorem factor_gcd (hp : p.Prime) (hq : q.Prime) (L r x : ℕ) :
    ∃ a b c, a ≤ r ∧ b ≤ r ∧ c ∣ L ∧
      Nat.gcd (length L p q r) x = q^b * (p^a * c) := by
  have h := Nat.gcd_dvd_left (length L p q r) x
  rw [length, mul_pow] at h
  obtain ⟨c, y, hc, hy, eq⟩ := Nat.dvd_mul.mp h
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hy
  obtain ⟨a,ha,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hq).mp hv
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  rw [length, mul_pow, ← eq]
  ring

private def diagonal (i : Fin r) := (i.val, r-1-i.val)

private theorem diagonal_inj : Function.Injective (diagonal (r := r)) := by
  intro i j h
  exact Fin.ext (congrArg Prod.fst h)

/-- A single part already identifies its class by uniqueness of the volume. -/
theorem marker_injective (hp : p.Prime) (hq : q.Prime) (pq : p < q) (hL : 0 < L) :
    Function.Injective (marker (r := r) L p q) := by
  intro u v h
  let single (i j : Fin r) : ℕ := if j = i then 1 else 0
  have eq : single u = single v := volume_unique hp hq pq hL
    (by simpa [single] using hp.one_lt) (by simpa [volume, single, mul_ite] using h)
  by_contra ne
  simpa [single, ne] using congrFun eq u

/-- The target digit at position i is exactly L times the population. -/
theorem read_population (K : Fin r → ℕ) (small : L * (∑ i, K i) < p)
    (space : p ^ (r+1) < q) (i : Fin r) :
    read p q (volume (marker L p q) K) i.val (r-1-i.val) = L * K i := by
  have rearrange : volume (marker L p q) K =
      ∑ j : Fin r, q^(r-1-j.val) * (p^j.val * (L * K j)) := by
    exact sum_congr rfl fun j _ => by rw [marker]; ring
  rw [rearrange, read_grid univ Fin.val (fun j : Fin r => r-1-j.val) (fun j => L*K j)
    (by rw [← mul_sum]; exact small) (fun j _ => ⟨j.isLt.le, by omega⟩) space
    i.isLt.le (show r-1-i.val ≤ r by omega)]
  change (∑ j with diagonal j = diagonal i, L * K j) = _
  simp [diagonal_inj.eq_iff, filter_eq']

/-- The diagonal cells use the entire available mass. Each part must
therefore land in one of these cells and contribute the full scale. -/
private theorem fill_diagonal [Fintype α] (hL : 0 < L) (K : Fin r → ℕ)
    (pos : α → ℕ × ℕ) (c : α → ℕ) (le : ∀ t, c t ≤ L)
    (cap : Fintype.card α ≤ ∑ i, K i)
    (digit : ∀ i, ∑ t with pos t = diagonal i, c t = L * K i) :
    Fintype.card α = ∑ i, K i ∧ ∀ t, (∃ i : Fin r, pos t = diagonal i) ∧ c t = L := by
  classical
  let D := univ.image (diagonal (r := r))
  let used (t : α) := if pos t ∈ D then c t else 0
  have total : (∑ t, used t) = L * ∑ i, K i := by
    unfold used D
    rw [← sum_filter, ← sum_fiberwise_eq_sum_filter, sum_image diagonal_inj.injOn, mul_sum]
    exact sum_congr rfl fun i _ => digit i
  have bound (t : α) (_ : t ∈ univ) : used t ≤ L := by
    unfold used
    split
    · exact le t
    · exact Nat.zero_le _
  have full : (∑ t, used t) = ∑ _ : α, L := by
    apply le_antisymm (sum_le_sum bound)
    rw [total, sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ cap
  constructor
  · rw [total, sum_const, card_univ, smul_eq_mul, Nat.mul_comm _ L] at full
    exact Nat.eq_of_mul_eq_mul_left hL full.symm
  · intro t
    have ht := (sum_eq_sum_iff_of_le bound).mp full t (mem_univ t)
    unfold used at ht
    split at ht
    · rename_i hit
      obtain ⟨i, _, hi⟩ := mem_image.mp hit
      exact ⟨⟨i, hi.symm⟩, ht⟩
    · exact (hL.ne ht).elim

/-- The cap on the number of parts forces equality in every digit.
In particular no part can carry a proper divisor of the scale L. -/
theorem force_populations [Fintype α] (hp : p.Prime) (hq : q.Prime)
    (hL : 0 < L) (K : Fin r → ℕ) (small : L * (∑ i, K i) < p) (space : p ^ (r+1) < q)
    (x : α → ℕ) (cap : Fintype.card α ≤ ∑ i, K i)
    (target : ∑ t, Nat.gcd (length L p q r) (x t) = volume (marker L p q) K) :
    Fintype.card α = ∑ i, K i ∧
      ∀ i : Fin r, #{t | Nat.gcd (length L p q r) (x t) = marker L p q i} = K i := by
  classical
  choose a b c data using fun t => factor_gcd hp hq L r (x t)
  let pos (t : α) := (a t, b t)
  let fibre (i : Fin r) := univ.filter fun t => pos t = diagonal i
  have le (t : α) : c t ≤ L := Nat.le_of_dvd hL (data t).2.2.1
  have mass : ∑ t, c t < p := by
    calc
      _ ≤ ∑ _ : α, L := sum_le_sum fun t _ => le t
      _ = L * Fintype.card α := by rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]
      _ < _ := (Nat.mul_le_mul_left _ cap).trans_lt small
  have eq : ∑ t, q ^ b t * (p ^ a t * c t) = volume (marker L p q) K :=
    (sum_congr rfl fun t _ => (data t).2.2.2.symm).trans target
  have digit (i : Fin r) : ∑ t ∈ fibre i, c t = L * K i := by
    have h := read_grid univ a b c mass (fun t _ => ⟨(data t).1, (data t).2.1⟩)
      space i.isLt.le (show r-1-i.val ≤ r by omega)
    rw [eq, read_population K small space] at h
    exact h.symm
  obtain ⟨card, full⟩ := fill_diagonal hL K pos c le cap digit
  have pq : p < q := (Nat.le_self_pow (by omega) p).trans_lt space
  refine ⟨card, fun i => ?_⟩
  have cells :
      (univ.filter fun t => Nat.gcd (length L p q r) (x t) = marker L p q i) = fibre i := by
    refine filter_congr fun t _ => ?_
    obtain ⟨⟨j, hj⟩, ht⟩ := full t
    have ha : a t = j.val := congrArg Prod.fst hj
    have hb : b t = r-1-j.val := congrArg Prod.snd hj
    have actual : Nat.gcd (length L p q r) (x t) = marker L p q j := by
      rw [(data t).2.2.2, ht, ha, hb, marker]
      ring
    rw [actual, hj, diagonal_inj.eq_iff, (marker_injective hp hq pq hL).eq_iff]
  rw [cells]
  apply Nat.eq_of_mul_eq_mul_left hL
  rw [← digit, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun t _ => (full t).2.symm

/-- The two-prime reading of a single upper-triangular entry. The input
integer is the exponent after scaling the lengths of each class. -/
theorem read_interaction (hp : p.Prime) (hq : q.Prime) (hL : 0 < L)
    (space : p ^ (r+1) < q) (s : Finset (Fin r × Fin r))
    (upper : ∀ a ∈ s, a.1 ≤ a.2) (A : Fin r × Fin r → ℕ)
    (small : ∀ a ∈ s, A a < p) {i j : Fin r} (h : (i,j) ∈ s) :
    read p q ((∑ a ∈ s, Nat.gcd (marker L p q a.1) (marker L p q a.2) * A a) / L)
      i.val (r-1-j.val) = A (i,j) := by
  have pq : p < q := (Nat.le_self_pow (by omega) p).trans_lt space
  have rearrange : (∑ a ∈ s, Nat.gcd (marker L p q a.1) (marker L p q a.2) * A a) =
      L * ∑ a ∈ s, q ^ (r-1-a.2.val) * (p ^ a.1.val * A a) := by
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [gcd_marker hp hq pq L (upper a ha)]
    ring
  let pos (a : Fin r × Fin r) := (a.1.val,r-1-a.2.val)
  have unique : Function.Injective pos := by
    intro x y h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
  have bound (u v : ℕ) : (∑ a ∈ s with pos a = (u,v), A a) < p := by
    by_cases hit : ∃ a ∈ s, pos a = (u,v)
    · obtain ⟨a,ha,eq⟩ := hit
      simpa [← eq, unique.eq_iff, filter_eq', ha] using small a ha
    · rw [sum_eq_zero fun a ha => (hit ⟨a,mem_filter.mp ha⟩).elim]
      exact hp.pos
  rw [rearrange, Nat.mul_div_cancel_left _ hL,
    read_square s (fun a => a.1.val) (fun a => r-1-a.2.val) A
      (fun a _ => ⟨a.1.isLt.le,by omega⟩) bound space i.isLt.le
      (show r-1-j.val ≤ r by omega)]
  change (∑ a ∈ s with pos a = pos (i,j), A a) = _
  simp [unique.eq_iff, filter_eq', h]

end GraphCounting.Wilf.Markers.ClassPairs
