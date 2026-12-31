module

public import GraphCounting.Wilf.QueryRecords
public import GraphCounting.Wilf.Support
public import GraphCounting.Wilf.UnaryTuple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # The joint table of incidence counts

A labelling determines one vector in the box. Its contribution to
a test of the vector is counted exactly once by summing the accepted
fibres. A requested vector changes the decoder test alone, so the
same bound applies to every entry of the table.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset PrimeSearch Turing.MultiTapeTM ComputableInPolyTime

variable {ι α : Type} [Fintype ι] {tier : ι → Fin 4} {d : ℕ}

private theorem offDiag_le {β : Type} [DecidableEq β] {U : Finset β} (small : U.card ≤ d^3) :
    U.offDiag.card ≤ d^6 := by
  apply le_trans _ (Incidence.comparisons small small)
  apply card_le_card
  intro z hz
  obtain ⟨left,right,_⟩ := mem_offDiag.mp hz
  exact mem_product.mpr ⟨left,right⟩

theorem quantity_le (hd : 0 < d) (f : ι → Multiset ℕ) (s : Statistic tier) :
    s.quantity d f ≤ d^6 := by
  have small (j : Fin 4) (I : Finset ι) : (family d j.val f I).card ≤ d^3 :=
    Incidence.class_card hd (by omega) (family_subset _ _ _ _)
  cases s with
  | population j I _ _ =>
    exact (small j I).trans (Nat.pow_le_pow_right hd (by decide))
  | containment j k I J _ _ _ _ =>
    exact (card_filter_le _ _).trans (Incidence.comparisons (small j I) (small k J))
  | overlap I _ =>
    rw [Statistic.quantity]
    exact (Nat.div_le_self _ _).trans ((card_filter_le _ _).trans (offDiag_le (small 2 I)))

variable [Fintype α]

/-- The number of labellings that realize v in all coordinates. -/
noncomputable def table (d : ℕ) (what : α → Statistic tier) (v : α → ℕ) : ℕ := by
  classical
  exact (familyLabels d what (fun w => decide (w = v))).card

/-- Specializing to the incidence vector counts assignments on the actual
subsets of the ground set. The auxiliary prime class is unique. -/
theorem table_assignments {A : Fin 4 → Type} [∀ j, Fintype (A j)] [Unique (A 0)]
    (hd : 0 < d) (what : α → Statistic (Support.tier A)) (v : α → ℕ) :
    table d what v = Nat.card {a : Support.Assignment (Fin d) A //
      (fun i => Support.quantity a (what i)) = v} := by
  classical
  rw [table, Support.familyLabels_card what _ hd (Fintype.card_fin _)]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro a
  simp

theorem table_sum [DecidableEq α] (hd : 0 < d) (what : α → Statistic tier) (test : (α → ℕ) → Bool) :
    (∑ v ∈ (Fintype.piFinset (fun _ : α => range (d^6+1))).filter (fun v => test v = true),
      table d what v) = (familyLabels d what test).card := by
  classical
  let vector (l : LayerPart d → ι) := fun i => (what i).quantity d (packLabel l)
  let accepted := (Fintype.piFinset (fun _ : α => range (d^6+1))).filter (fun v => test v = true)
  have cover (l) (hl : l ∈ familyLabels d what test) : vector l ∈ accepted := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (mem_filter.mp hl).2.2⟩
    exact fun i => mem_range.mpr (Nat.lt_succ_of_le (quantity_le hd _ (what i)))
  rw [card_eq_sum_card_fiberwise (f := vector) (t := accepted) cover]
  refine sum_congr rfl fun v hv => ?_
  have pass := (mem_filter.mp hv).2
  unfold table
  apply congrArg Finset.card
  ext l
  simp only [familyLabels, mem_filter, mem_univ, true_and, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1, (congrArg test h.2).trans pass⟩,h.2⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

variable [LinearOrder ι] {Y : Type} {src : Y ↪ List Bool} {n : Y → ℕ} {v : Y → α → ℕ}

/-- Lemma 5.1 with a single unary query index. The table is used at
positive orders. To give a total function, decode order zero as one. -/
theorem unary_table_batch (what : α → Statistic tier) (T : UnaryPair.Tuple α) :
    Bounded encUnary (fun _ => True)
      (fun y => capBound (Fintype.card ι) (max 1 (T.code.symm y).1))
      (fun y => table (max 1 (T.code.symm y).1) what (T.code.symm y).2) := by
  classical
  have order := unary_max.comp ((const 1).prod ((fst encUnary (encPi encUnary)).comp T.read))
  have vector := (snd encUnary (encPi encUnary)).comp T.read
  apply family_batch what order (fun y => show 1 ≤ max 1 (T.code.symm y).1 from le_max_left _ _)
    (test := fun y w => decide (w = (T.code.symm y).2))
  exact decide_eq' (snd encUnary (encPi encUnary)) (vector.comp (fst encUnary (encPi encUnary)))

theorem table_batch (what : α → Statistic tier)
    (hn : ComputableInPolyTime n src encUnary) (hp : ∀ y, 0 < n y)
    (hv : ComputableInPolyTime v src (encPi encUnary)) :
    Bounded src (fun _ => True) (fun y => capBound (Fintype.card ι) (n y))
      (fun y => table (n y) what (v y)) := by
  obtain ⟨T⟩ := UnaryPair.tuple α
  have code := T.write.comp (hn.prod hv)
  have batch := (unary_table_batch what T).pre code (good := fun _ => True) (fun _ _ => trivial)
  have size (y) : max 1 (n y) = n y := max_eq_right (show 1 ≤ n y from hp y)
  simpa only [Function.comp_def,Equiv.symm_apply_apply,size] using batch

end GraphCounting.Wilf.Query
