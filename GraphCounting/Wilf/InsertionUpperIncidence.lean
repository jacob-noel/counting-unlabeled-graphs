module

public import GraphCounting.Wilf.InsertionStripSpace

/-! # Incidences at one representative per cycle

The cost for Proposition 12.2 uses the degree at one representative,
without the multiplier given by the cycle length. The phase enumeration
identifies all orbits with fewer than two such incidences.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Finset Strip
open scoped Classical

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

abbrev count (σ : Equiv.Perm (Fin n)) := Fintype.card (Cycles σ)

/-- All incidences in a single orbit at the chosen representatives. -/
def incidences (o : PairOrbit σ) := ∑ c : Cycles σ, cycleDegree (orbitGraph o) c

theorem incidence_sum [Fintype (PairOrbit σ)] :
    ∑ o : PairOrbit σ, incidences o = count σ * (n-1) := by
  have top : Fixes σ ⊤ := by intro i j; simp
  have all (o : PairOrbit σ) : orbitBits ⟨_,top⟩ o := by
    refine Quotient.inductionOn o ?_
    rintro ⟨⟨u,v⟩,ne⟩
    exact ne
  unfold incidences
  rw [sum_comm, ← smul_eq_mul, count, ← card_univ, ← sum_const]
  refine sum_congr rfl fun c _ => ?_
  have eq := degree_by_orbit ⟨_,top⟩ c
  simp only [all, ite_true] at eq
  rw [← eq, cycleDegree]
  change Nat.card {w : Fin n // c.out ≠ w} = n-1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_ne, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

private theorem between_positive {u v : Fin n} (ne : u ≠ v) {c d : Cycles σ}
    (hu : classOf σ u = c) (hv : classOf σ v = d) (cd : c ≠ d) :
    1 ≤ cycleDegree (orbitGraph (pairClass σ u v ne)) c := by
  rw [between_degree ne hu hv cd]
  exact Nat.div_pos (Nat.gcd_le_right _ (cycleLen_pos d))
    (Nat.gcd_pos_of_pos_left _ (cycleLen_pos c))

/-- Every orbit between two cycles meets both representatives. -/
theorem two_between {u v : Fin n} (ne : u ≠ v) {c d : Cycles σ}
    (hu : classOf σ u = c) (hv : classOf σ v = d) (cd : c ≠ d) :
    2 ≤ incidences (pairClass σ u v ne) := by
  have left := between_positive ne hu hv cd
  have right := between_positive ne.symm hv hu (Ne.symm cd)
  rw [← pairClass_swap σ u v ne] at right
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun e =>
    cycleDegree (orbitGraph (pairClass σ u v ne)) e)
    (subset_univ ({c,d} : Finset (Cycles σ))))
  rw [sum_pair cd]
  exact Nat.add_le_add left right

private theorem within_count (c : Cycles σ) (i : Fin (slots c c)) :
    incidences (slotOrbit σ ⟨(c,c),i⟩) =
      if 2 * (i.val+1) = cycleLen c then 1 else 2 := by
  have lt : offset c c i.val < cycleLen c := by
    have hi := i.isLt
    simp [slots] at hi
    simp [offset]
    omega
  rw [incidences, sum_eq_single_of_mem c (mem_univ _)]
  · rw [slotOrbit, within_degree c lt (slot_ne c c i)]
    simp [offset]
  · intro d _ ne
    exact away_degree (slot_ne c c i) d
      (by simpa using Ne.symm ne) (by simpa using Ne.symm ne)

/-- A shortfall forces a diameter and hence determines its unique slot. -/
theorem exceptional {o : PairOrbit σ} (h : incidences o < 2) :
    ∃ c : Cycles σ, 2 ≤ cycleLen c ∧ ∃ i : Fin (slots c c),
      2 * (i.val+1) = cycleLen c ∧ o = slotOrbit σ ⟨(c,c),i⟩ := by
  obtain ⟨⟨⟨c,d⟩,i⟩,rfl⟩ := (slotEquiv σ).surjective o
  by_cases eq : c = d
  · subst d
    change incidences (slotOrbit σ ⟨(c,c),i⟩) < 2 at h
    rw [within_count] at h
    split at h
    · next e => exact ⟨c,by omega,i,e,rfl⟩
    · omega
  · exact (h.not_ge (two_between (slot_ne c d i) (classOf_out σ c)
      (by simp : classOf σ ((σ ^ offset c d i.val) d.out) = d) eq)).elim

theorem exceptional_bound [Fintype (PairOrbit σ)] :
    #{o : PairOrbit σ | incidences o < 2} ≤ n - count σ := by
  let short := univ.filter (fun o : PairOrbit σ => incidences o < 2)
  let long := univ.filter (fun c : Cycles σ => 2 ≤ cycleLen c)
  have pick (o : ↥short) := exceptional (mem_filter.mp o.property).2
  let cycle (o : ↥short) : ↥long :=
    ⟨(pick o).choose,mem_filter.mpr ⟨mem_univ _,(pick o).choose_spec.1⟩⟩
  have inj : Function.Injective cycle := by
    intro o p e
    obtain ⟨i,hi,ho⟩ := (pick o).choose_spec.2
    obtain ⟨j,hj,hp⟩ := (pick p).choose_spec.2
    have eq : (pick o).choose = (pick p).choose := congrArg Subtype.val e
    apply Subtype.ext
    rw [ho,hp]
    generalize (pick o).choose = c at i hi eq ⊢
    subst c
    rw [show i = j from Fin.ext (by omega)]
  refine (card_le_card_of_injective inj).trans ?_
  suffices long.card + count σ ≤ n from Nat.le_sub_of_add_le this
  rw [show long.card = ∑ c : Cycles σ, if 2 ≤ cycleLen c then 1 else 0 from card_filter _ _,
    show count σ = ∑ _ : Cycles σ, 1 by simp [count], ← sum_add_distrib]
  refine le_trans ?_ (sum_cycleLen σ).le
  refine sum_le_sum fun c _ => ?_
  have := cycleLen_pos c
  split <;> omega

theorem ordinary_bound [Fintype (PairOrbit σ)] :
    2 * #{o : PairOrbit σ | 2 ≤ incidences o} ≤ count σ * (n-1) := by
  rw [← incidence_sum, mul_comm, ← smul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun o h => (mem_filter.mp h).2)).trans
    (sum_le_sum_of_subset (subset_univ _))

end GraphCounting.Wilf.Insertion.Upper
