module

public import GraphCounting.Wilf.PairPhases
public import GraphCounting.Wilf.Exponent

/-! Sum the numbers of relative phases over all cycles. Mathlib's
`cycleType` omits fixed points, so their contribution is split off last. -/

@[expose] public section

namespace GraphCounting.Wilf

open Finset Equiv.Perm

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

private theorem slots_pair (C D : Cycles σ) (h : C ≠ D) :
    slots C D + slots D C = (cycleLen C).gcd (cycleLen D) := by
  rcases h.lt_or_gt with hlt | hlt
  · simp [slots, hlt, hlt.not_gt, h.symm]
  · simp [slots, hlt, hlt.not_gt, h, Nat.gcd_comm]

private theorem sum_slots (S : Finset (Cycles σ)) :
    ∑ C ∈ S, ∑ D ∈ S, slots C D = E (S.val.map cycleLen) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons C S h ih =>
    have extra : ∑ D ∈ S, slots C D + ∑ D ∈ S, slots D C =
        gcdSum (cycleLen C) (S.val.map cycleLen) := by
      rw [← sum_add_distrib, gcdSum, Multiset.map_map]
      refine sum_congr rfl fun D hD => slots_pair C D ?_
      exact fun he => h (he.symm ▸ hD)
    simp only [sum_cons, cons_val, Multiset.map_cons, E_cons, sum_add_distrib, ih]
    have hC : slots C C = cycleLen C / 2 := by simp [slots]
    omega

/-- All cycle lengths, including one for each fixed point. -/
noncomputable def fullType (σ : Equiv.Perm (Fin n)) : Multiset ℕ :=
  (univ : Finset (Cycles σ)).val.map cycleLen

theorem fullType_sum (σ : Equiv.Perm (Fin n)) : (fullType σ).sum = n :=
  sum_cycleLen σ

theorem pairOrbits_fullType (σ : Equiv.Perm (Fin n)) :
    Nat.card (PairOrbit σ) = E (fullType σ) :=
  (card_pairOrbits_slots σ).trans (sum_slots univ)

private theorem singleton_sum {α : Type} (S : Finset α) (f : α → ℕ) :
    ∑ x ∈ S, ({f x} : Multiset ℕ) = S.val.map f := by
  simpa only [Multiset.map_map, Function.comp_def] using!
    (Multiset.sum_map_singleton (S.val.map f))

private theorem moved_cycleLen (C : Cycles σ) (h : σ C.out ≠ C.out) :
    cycleLen C = (σ.cycleOf C.out).supportFinset.card := by
  unfold cycleLen
  apply congrArg Finset.card
  ext i
  rw [mem_vertices, mem_supportFinset_cycleOf_iff' h]
  have hi : σ.SameCycle C.out i ↔ classOf σ C.out = classOf σ i :=
    ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  rw [hi, classOf_out, eq_comm]

private theorem fixed_cycleLen (C : Cycles σ) (h : σ C.out = C.out) :
    cycleLen C = 1 := by
  have hd : cycleLen C ∣ 1 := (phase_zero_iff C).mp (by simpa using h)
  exact Nat.eq_one_of_dvd_one hd

/-- Each class of moved vertices gives exactly one cycle factor. -/
private theorem moved_sum (σ : Equiv.Perm (Fin n)) :
    ∑ C : Cycles σ with σ C.out ≠ C.out, ({cycleLen C} : Multiset ℕ) = σ.cycleType := by
  rw [cycleType_def, ← singleton_sum]
  refine sum_bij (fun C _ => σ.cycleOf C.out) ?_ ?_ ?_ ?_
  · intro C hC
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr (mem_filter.mp hC).2)
  · intro C hC D hD he
    have hsame := (sameCycle_iff_cycleOf_eq_of_mem_supportFinset
      (mem_supportFinset_iff.mpr (mem_filter.mp hC).2)
      (mem_supportFinset_iff.mpr (mem_filter.mp hD).2)).mpr he
    simpa using (Quotient.sound hsame : classOf σ C.out = classOf σ D.out)
  · intro c hc
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
    have hx' := mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hc hx)
    have he : σ.cycleOf x = c := ((σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc x).mpr hx).symm
    have hs : σ.SameCycle (classOf σ x).out x := Quotient.exact (classOf_out σ _)
    exact ⟨classOf σ x, mem_filter.mpr ⟨mem_univ _, mt hs.apply_eq_self_iff.mp hx'⟩,
      hs.cycleOf_eq.trans he⟩
  · intro C hC
    simp only [Function.comp_apply, moved_cycleLen C (mem_filter.mp hC).2]

/-- Mathlib records the remaining cycles once the 1-cycles are removed. -/
theorem fullType_eq (σ : Equiv.Perm (Fin n)) :
    fullType σ = Multiset.replicate (n - σ.cycleType.sum) 1 + σ.cycleType := by
  let T := univ.filter fun C : Cycles σ => σ C.out = C.out
  have ht : (∑ C ∈ T, ({cycleLen C} : Multiset ℕ)) = Multiset.replicate T.card 1 := by
    rw [singleton_sum, ← Finset.card_val, ← Multiset.map_const' T.val 1]
    exact Multiset.map_congr rfl fun C hC => fixed_cycleLen C (mem_filter.mp hC).2
  have h : fullType σ = Multiset.replicate T.card 1 + σ.cycleType := by
    rw [fullType, ← singleton_sum,
      ← sum_filter_add_sum_filter_not _ (fun C => σ C.out = C.out), ht, moved_sum]
  have hc := fullType_sum σ
  rw [h, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hc
  rw [h, show n - σ.cycleType.sum = T.card by omega]

theorem E_fixed (s : Multiset ℕ) (k : ℕ) :
    E (Multiset.replicate k 1 + s) = k.choose 2 + k * s.card + E s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, E_cons, ih, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.succ_mul]
    simp [gcdSum]
    omega

/-- Pair-orbit count with the contributions of fixed vertices displayed. -/
theorem pairOrbits_cycleType (σ : Equiv.Perm (Fin n)) :
    Nat.card (PairOrbit σ) = (n - σ.cycleType.sum).choose 2 +
      (n - σ.cycleType.sum) * σ.cycleType.card + E σ.cycleType := by
  rw [pairOrbits_fullType, fullType_eq, E_fixed]

end GraphCounting.Wilf
