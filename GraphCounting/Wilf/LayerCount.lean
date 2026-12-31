module

public import GraphCounting.Wilf.LayerBatch
public import GraphCounting.Wilf.Labelling

/-! # Counting actual labellings by a test of joint statistics

We partition the labellings by their unique numerical record. A passing
record counts the corresponding labellings exactly once. The auxiliary
prime class may be fixed to one label by making tier zero a singleton.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers Turing.MultiTapeTM

variable {ι : Type} [Fintype ι] [LinearOrder ι]

/-- Each element of the finite population receives just one label. -/
noncomputable def labels (n : ℕ) (tier : ι → Fin 4) (test : Record ι → Bool) :
    Finset (LayerPart n → ι) := by
  classical
  exact univ.filter fun l => placed n tier (packLabel l) ∧ test (Record.ofTuple (packLabel l))

theorem mem_labels {n : ℕ} {tier : ι → Fin 4} {test : Record ι → Bool}
    {l : LayerPart n → ι} : l ∈ labels n tier test ↔
    placed n tier (packLabel l) ∧ test (Record.ofTuple (packLabel l)) = true := by
  classical
  simp [labels]

theorem record_mem {n : ℕ} (l : LayerPart n → ι) :
    Record.ofTuple (packLabel l) ∈ records ι n := by
  let S (i : ι) := (packLabel l i).sum
  let K (i : ι) := (packLabel l i).card
  have shape : packLabel l ∈ tuples S K := mem_tuples.mpr
    (fun _ => ⟨rfl,rfl,fun _ hx => packLabel_large hx⟩)
  have total : ∑ i, S i = (allParts n).sum := by
    have h := (tuple_group shape univ).1
    rw [sum_packLabel] at h
    exact h.symm
  have bound (i : ι) : S i ≤ (allParts n).sum := by
    rw [← total]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have size (i : ι) := (bound i).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  apply Fintype.mem_piFinset.mpr
  intro a
  rw [mem_range, limit, Nat.lt_succ_iff]
  rcases a with i | i | a
  · exact size i
  · have small := two_mul_card_le (mem_tuples.mp shape i).2.2
    exact le_trans (by omega : (packLabel l i).card ≤ (packLabel l i).sum) (size i)
  · exact entry_bound bound shape a.val

theorem labels_fibre {n : ℕ} (hn : 0 < n) (tier : ι → Fin 4) (test : Record ι → Bool)
    (r : Record ι) :
    #{l ∈ labels n tier test | Record.ofTuple (packLabel l) = r} =
      if test r then Record.count n tier r else 0 := by
  classical
  split
  · next pass =>
    rw [Record.count_eq hn, ← card_packLabel _ (fun _ h => (mem_filter.mp h).2.total)]
    apply congrArg Finset.card
    ext l
    simp only [mem_filter, mem_labels, mem_univ, true_and, Record.mem_members]
    constructor
    · rintro ⟨⟨place,_⟩,eq⟩
      exact ⟨⟨eq, fun _ _ hx => packLabel_large hx⟩, place⟩
    · rintro ⟨⟨eq,_⟩,place⟩
      exact ⟨⟨place, eq.symm ▸ pass⟩,eq⟩
  · next fail =>
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro l hl
    simp only [mem_filter, mem_labels] at hl
    exact fail (hl.2 ▸ hl.1.2)

theorem labels_card {n : ℕ} (hn : 0 < n) (tier : ι → Fin 4) (test : Record ι → Bool) :
    (labels n tier test).card = total n tier test := by
  rw [card_eq_sum_card_fiberwise (f := fun l => Record.ofTuple (packLabel l))
    (t := records ι n) (fun l _ => record_mem l)]
  exact sum_congr rfl fun r _ => labels_fibre hn tier test r

/-- A polynomial-time test of the joint record yields a batch whose
answers are ordinary two-index gcd cells. -/
theorem labels_from {table : ℕ → ℕ → ℕ} (oracle : Markers.CellOracle table)
    {Y : Type} {src : Y ↪ List Bool} {n : Y → ℕ}
    (tier : ι → Fin 4) (hn : ComputableInPolyTime n src encUnary) (hp : ∀ y, 0 < n y)
    {test : Y → Record ι → Bool}
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd src (encPi encUnary)) encBool) :
    FromTable table src (fun y => (labels (n y) tier (test y)).card) := by
  simp_rw [labels_card (hp _)]
  exact total_from oracle tier hn ht

end GraphCounting.Wilf.PrimeSearch
