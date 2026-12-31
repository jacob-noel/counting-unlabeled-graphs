module

public import GraphCounting.Wilf.ClassCellData
public import GraphCounting.Wilf.ClassPairsTime
public import GraphCounting.Wilf.CappedCounts

/-! # Forcing the classes at one loss

Equation (4.3) identifies the class of a scaled part x by gcd(M,x).
The cap forces these classes to exhaust the type. Dividing each class
by its marker and using the total volume then recovers the tuple.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset Padding

variable {r B : ℕ} {S K : Fin r → ℕ} {f : Fin r → Multiset ℕ} {s : Multiset ℕ}

def requestedLoss (B : ℕ) (K : Fin r → ℕ) : ℕ :=
  period r B * (∑ i, K i) - volume (classMarker r B) K

noncomputable def selected (B : ℕ) (S K : Fin r → ℕ) :=
  Capped.layer (volume (classMarker r B) S) (∑ i, K i) (period r B) (requestedLoss B K)

theorem period_pos (hr : 0 < r) (hB : 0 < B) : 0 < period r B :=
  Nat.mul_pos (scale_pos hr hB)
    (Nat.pow_pos (Nat.mul_pos (rowPrime_spec hr hB).1.pos (columnPrime_spec hr hB).1.pos))

theorem marker_pos (hr : 0 < r) (hB : 0 < B) (i : Fin r) : 0 < classMarker r B i :=
  Nat.mul_pos (Nat.mul_pos (scale_pos hr hB) (Nat.pow_pos (rowPrime_spec hr hB).1.pos))
    (Nat.pow_pos (columnPrime_spec hr hB).1.pos)

theorem marker_inj (hr : 0 < r) (hB : 0 < B) : Function.Injective (classMarker r B) :=
  marker_injective (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (primes_lt hr hB) (scale_pos hr hB)

theorem small_part (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) (i : Fin r) {x : ℕ} (hx : x ∈ f i) :
    0 < x ∧ x < rowPrime r B := by
  obtain ⟨size, _, pos⟩ := mem_positiveTuples.mp hf i
  exact ⟨pos _ hx, ((Multiset.le_sum_of_mem hx).trans_eq size).trans_lt
    ((single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt
      (totals_small hr hB sb))⟩

theorem gcd_part (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) (i : Fin r) {x : ℕ}
    (hx : x ∈ dilate (classMarker r B i) (f i)) :
    Nat.gcd (period r B) x = classMarker r B i := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨pos, bound⟩ := small_part hr hB sb hf i hy
  exact gcd_length (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
    (primes_lt hr hB) _ i pos bound

theorem pack_selected (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) : pack univ (classMarker r B) f ∈ selected B S K := by
  have shape := mem_positiveTuples.mp hf
  refine Capped.mem_layer.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [sum_pack]
    exact sum_congr rfl fun i _ => by rw [(shape i).1]
  · intro x hx
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.mul_pos (marker_pos hr hB i) ((shape i).2.2 _ ha)
  · rw [card_pack]
    exact le_of_eq (sum_congr rfl fun i _ => (shape i).2.1)
  · have row (i : Fin r) :
        gcdSum (period r B) (dilate (classMarker r B i) (f i)) = classMarker r B i * K i := by
      unfold gcdSum
      rw [Multiset.map_congr (g := fun _ => classMarker r B i) rfl
        (fun _ hx => gcd_part hr hB sb hf i hx)]
      simp [Nat.mul_comm, (shape i).2.1]
    have rows (I : Finset (Fin r)) : gcdSum (period r B) (pack I (classMarker r B) f) =
        ∑ i ∈ I, classMarker r B i * K i := by
      induction I using Finset.induction_on with
      | empty => simp [pack]
      | @insert i I hi ih =>
        rw [pack, sum_insert hi, sum_insert hi, ← row, ← ih]
        simp [gcdSum, pack]
    rw [slotLoss, rows, requestedLoss, volume]

def classParts (B : ℕ) (s : Multiset ℕ) (i : Fin r) :=
  s.filter fun x => Nat.gcd (period r B) x = classMarker r B i

def divideClasses (B : ℕ) (s : Multiset ℕ) (i : Fin r) :=
  (classParts B s i).map (· / classMarker r B i)

theorem divide_pack (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) : divideClasses B (pack univ (classMarker r B) f) = f := by
  funext i
  have split (I : Finset (Fin r)) : classParts B (pack I (classMarker r B) f) i =
      ∑ j ∈ I, classParts B (dilate (classMarker r B j) (f j)) i := by
    induction I using Finset.induction_on with
    | empty => simp [pack, classParts]
    | @insert j I hj ih =>
      rw [pack, sum_insert hj, sum_insert hj, ← ih]
      exact Multiset.filter_add _ _ _
  have part : classParts B (pack univ (classMarker r B) f) i = dilate (classMarker r B i) (f i) := by
    rw [split, sum_eq_single_of_mem i (mem_univ _)]
    · exact Multiset.filter_eq_self.mpr fun _ hx => gcd_part hr hB sb hf i hx
    · intro j _ hj
      exact Multiset.filter_eq_nil.mpr fun _ hx he =>
        hj (marker_inj hr hB ((gcd_part hr hB sb hf j hx).symm.trans he))
  rw [divideClasses, part, dilate, Multiset.map_map]
  exact (Multiset.map_congr (g := id) rfl fun y _ =>
    Nat.mul_div_cancel_left y (marker_pos hr hB i)).trans (Multiset.map_id _)

theorem dilate_divide (B : ℕ) (s : Multiset ℕ) (i : Fin r) :
    dilate (classMarker r B i) (divideClasses B s i) = classParts B s i := by
  rw [dilate, divideClasses, Multiset.map_map]
  apply Eq.trans _ (Multiset.map_id _)
  refine Multiset.map_congr rfl fun x hx => Nat.mul_div_cancel' ?_
  rw [← (Multiset.mem_filter.mp hx).2]
  exact Nat.gcd_dvd_right _ _

/-- Label the occurrences in a multiset temporarily to count the fibres of its gcd map. -/
private theorem populations (hr : 0 < r) (hB : 0 < B) (kb : ∀ i, K i ≤ B)
    (hs : s ∈ selected B S K) :
    s.card = ∑ i, K i ∧ ∀ i : Fin r, (classParts B s i).card = K i := by
  obtain ⟨_, _, card, loss⟩ := Capped.mem_layer.mp hs
  have target : gcdSum (period r B) s = volume (classMarker r B) K := by
    have full := slotLoss_add_gcdSum (period_pos hr hB) card
    have le : volume (classMarker r B) K ≤ period r B * ∑ i, K i := by
      unfold volume
      rw [mul_sum]
      refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
      have eq := gcd_length (rowPrime_spec hr hB).1 (columnPrime_spec hr hB).1
        (primes_lt hr hB) (scale r B) i Nat.one_pos (rowPrime_spec hr hB).1.one_lt
      exact eq.ge.trans (Nat.le_of_dvd (period_pos hr hB) (Nat.gcd_dvd_left _ _))
    rw [loss, requestedLoss] at full
    omega
  obtain ⟨x, h⟩ : ∃ x : Fin s.card → ℕ, univ.val.map x = s := by
    obtain ⟨l, rfl⟩ := Quotient.exists_rep s
    exact ⟨l.get, (Fin.univ_val_map l.get).trans
      (congrArg (fun v : List ℕ => (v : Multiset ℕ)) (List.ofFn_get l))⟩
  have sum : ∑ a, Nat.gcd (period r B) (x a) = volume (classMarker r B) K := by
    rw [← target, gcdSum]
    conv_rhs => arg 1; arg 2; rw [← h]
    rw [Multiset.map_map]
    rfl
  obtain ⟨total, count⟩ := class_populations hr hB kb x (by simpa using card) sum
  refine ⟨by simpa using total, fun i => ?_⟩
  rw [classParts, ← count i]
  conv_lhs => arg 1; arg 2; rw [← h]
  rw [Multiset.filter_map, Multiset.card_map]
  rfl

theorem pack_divide (hr : 0 < r) (hB : 0 < B) (kb : ∀ i, K i ≤ B)
    (hs : s ∈ selected B S K) : pack univ (classMarker r B) (divideClasses B s) = s := by
  obtain ⟨full, count⟩ := populations hr hB kb hs
  classical
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro x
    have split (I : Finset (Fin r)) :
        (pack I (classMarker r B) (divideClasses B s)).count x =
          ∑ i ∈ I, (classParts B s i).count x := by
      induction I using Finset.induction_on with
      | empty => simp [pack]
      | @insert i I hi ih =>
        rw [pack, sum_insert hi, sum_insert hi, Multiset.count_add, dilate_divide, ← ih]
        rfl
    rw [split]
    simp only [classParts, Multiset.count_filter]
    by_cases he : ∃ i : Fin r, Nat.gcd (period r B) x = classMarker r B i
    · obtain ⟨i, hi⟩ := he
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      exact fun j _ hj => ite_eq_right (fun h => hj (marker_inj hr hB (h.symm.trans hi)))
    · simp [show ∀ i : Fin r, Nat.gcd (period r B) x ≠ classMarker r B i from not_exists.mp he]
  · rw [full, card_pack]
    simp only [divideClasses, Multiset.card_map, count, le_refl]

/-- Volume uniqueness applies only after the cap has forced all K parts
into the right classes. It gives their individual quotient sums. -/
theorem divide_mem (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B) (kb : ∀ i, K i ≤ B)
    (hs : s ∈ selected B S K) : divideClasses B s ∈ positiveTuples S K := by
  obtain ⟨size, pos, _, _⟩ := Capped.mem_layer.mp hs
  have totals : (fun i : Fin r => (divideClasses B s i).sum) = S := by
    apply class_totals hr hB sb
    change (∑ i, classMarker r B i * (divideClasses B s i).sum) = _
    rw [← sum_pack, pack_divide hr hB kb hs, size]
  apply mem_positiveTuples.mpr
  intro i
  refine ⟨congrFun totals i, ?_, ?_⟩
  · rw [divideClasses, Multiset.card_map, (populations hr hB kb hs).2 i]
  · intro x hx
    have mem : classMarker r B i * x ∈ dilate (classMarker r B i) (divideClasses B s i) :=
      Multiset.mem_map.mpr ⟨x, hx, rfl⟩
    rw [dilate_divide] at mem
    exact Nat.pos_of_mul_pos_left (pos _ (Multiset.mem_filter.mp mem).1)

end GraphCounting.Wilf.Markers.ClassPairs
