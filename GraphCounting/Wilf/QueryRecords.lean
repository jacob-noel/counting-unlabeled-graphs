module

public import GraphCounting.Wilf.QueryShifts
public import GraphCounting.Wilf.FamilyBatch

/-! # One cap for the complete list of records

Use a common bound for all records. The incidence test and the
layer totals are checked before any requests are sent, so the
maximum is taken only over splits passing both tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Turing.MultiTapeTM ComputableInPolyTime PrimeSearch PrimeSearch.Record Markers

variable {ι Y : Type} [Fintype ι] [LinearOrder ι] {src : Y ↪ List Bool}
  {n : Y → ℕ} {r : Y → Record ι}

/-- Split counts add to the intended number of parts even for records
which have not yet been shown realizable. -/
theorem split_counts {d : ℕ} (hd : 0 < d) {tier : ι → Fin 4} {R : Record ι}
    (h : check d tier R = true) :
    (∑ i, counts R i) = (allParts d).card := by
  have split : (∑ j, ∑ i ∈ group tier j, counts R i) = ∑ i, counts R i :=
    sum_fiberwise_of_maps_to (g := tier) (fun _ _ => mem_univ _) _
  simp only [check, layerCheck, primeCheck, productCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨prime,pair⟩,triple⟩,_⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨small,points⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := prime
  rw [← split, Fin.sum_univ_four, small, points, pair.1.1.1, triple.1.1.1]
  simp only [allParts, Multiset.card_add, Multiset.coe_card, active_length hd]

theorem split_bound {d : ℕ} (hd : 0 < d) {tier : ι → Fin 4} {R : Record ι}
    (h : check d tier R = true) (i : ι) : counts R i ≤ boxBound d := by
  have entry : counts R i ≤ ∑ j, counts R j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [split_counts hd h] at entry
  apply (entry.trans (parts_card hd)).trans
  have term (k : ℕ) (hk : k ≤ 102) : d^k ≤ d^102 := Nat.pow_le_pow_right hd hk
  calc
    _ ≤ primeConstant * d^102 + d^102 + d^102 + d^102 := by
      have high := (Q_bound hd).trans (Nat.mul_le_mul_left primeConstant (term 16 (by decide)))
      have one := term 1 (by decide)
      rw [pow_one] at one
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add high one) (term 2 (by decide)))
        (term 3 (by decide))
    _ = (primeConstant+3) * d^102 := by rw [add_mul, Nat.mul_comm 3]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide : primeConstant+3 ≤ boxConstant)

theorem record_batch {ok : Y → Prop}
    (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src (encPi encUnary)) (tier : ι → Fin 4)
    (hp : ∀ y, 0 < n y)
    (hb : ∀ y, ok y → ∀ i, r y i < limit (n y)) :
    Bounded src ok (fun y => capBound (Fintype.card ι) (n y))
      (fun y => Record.count (n y) tier (r y)) := by
  have mass := cell_batch (ok := fun y => ok y ∧ check (n y) tier (r y)) (d := n)
    (S := fun y => sizes (r y)) (K := fun y => counts (r y)) (A := fun y => matrix (r y))
    (sizes_poly hr) (counts_poly hr) (matrix_poly hr) hp
    (fun y hy i => entry_le_box (hp y) (hb y hy.1 (.inl i)))
    (fun y hy i => split_bound (hp y) hy.2 i)
  have input := fst src encNat
  have correct := correctCell_poly (S := fun p : Y × ℕ => sizes (r p.1))
    (hn.comp input) (fun i => (sizes_poly hr i).comp input) (snd src encNat)
  exact (mass.post correct).select_of (check_poly hn hr tier) (fun _ hy passed => ⟨hy,passed⟩)

theorem totals
    (tier : ι → Fin 4) (hn : ComputableInPolyTime n src encUnary)
    (hp : ∀ y, 0 < n y) {test : Y → Record ι → Bool}
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd src (encPi encUnary)) encBool) :
    Bounded src (fun _ => True) (fun y => capBound (Fintype.card ι) (n y))
      (fun y => total (n y) tier (test y)) := by
  have input := fst src (encPi (Index := Coord ι) encUnary)
  have recd := snd src (encPi (Index := Coord ι) encUnary)
  have cells := record_batch (ok := Bounded.within (fun _ => True) (limit ∘ n))
    (hn.comp input) recd tier (fun p => hp p.1) (fun _ valid => valid.2)
  exact Bounded.sum_all (ok := fun _ => True) (budget := fun y => capBound (Fintype.card ι) (n y))
    (limit_poly hn) (fun _ => Nat.succ_pos _) (cells.select ht)

theorem family_batch {α : Type} [Fintype α] {tier : ι → Fin 4}
    (what : α → Statistic tier) (hn : ComputableInPolyTime n src encUnary)
    (hp : ∀ y, 0 < n y) {test : Y → (α → ℕ) → Bool}
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd src (encPi encUnary)) encBool) :
    Bounded src (fun _ => True) (fun y => capBound (Fintype.card ι) (n y))
      (fun y => (familyLabels (n y) what (test y)).card) := by
  simp_rw [familyLabels_eq (hp _), labels_card (hp _)]
  apply totals tier hn hp
  have input := fst src (encPi (Index := Coord ι) encUnary)
  have recd := snd src (encPi (Index := Coord ι) encUnary)
  have readAll : ComputableInPolyTime
      (fun p : Y × Record ι => fun i => (what i).read (n p.1) p.2)
      (encProd src (encPi encUnary)) (encPi encUnary) := by
    apply ComputableInPolyTime.pi
    exact fun i => (what i).read_poly (hn.comp input) recd
  exact ht.comp (input.prod readAll)

end GraphCounting.Wilf.Query
