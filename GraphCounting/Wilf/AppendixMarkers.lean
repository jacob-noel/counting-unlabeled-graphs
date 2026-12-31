module

public import GraphCounting.Wilf.AppendixBatch
public import GraphCounting.Wilf.ClassCellBatch

/-! # Returning to the two-prime marker layers

Every selected type has exactly K nontrivial parts. On this layer the
internal exponent is V/2, so the difference between D and Z is a known
binary shift. It cancels the internal normalization in the class decoder.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset GraphCounting.Wilf.Membership
open Markers Markers.ClassPairs

variable {r B : ℕ} {S K : Fin r → ℕ} {s : Multiset ℕ}

private theorem even_scale (r B : ℕ) : 2 ∣ scale r B :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _

theorem period_ge_two (hr : 0 < r) (hB : 0 < B) : 2 ≤ period r B :=
  Nat.le_of_dvd (period_pos hr hB) (dvd_mul_of_dvd_left (even_scale _ _) _)

private theorem selected_shape (hr : 0 < r) (hB : 0 < B)
    (sb : ∀ i, S i ≤ B) (kb : ∀ i, K i ≤ B) (hs : s ∈ selected B S K) :
    admissible (∑ i, K i) s ∧ H s = volume (classMarker r B) S / 2 := by
  have hf := divide_mem hr hB sb kb hs
  rw [← pack_divide hr hB kb hs]
  refine ⟨⟨?_, ?_⟩, H_scaled hr hB sb hf⟩
  · rw [card_pack]
    exact sum_congr rfl fun i _ => (mem_positiveTuples.mp hf i).2.1
  · intro x hx
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hi
    have le : 2 ≤ classMarker r B i := Nat.le_of_dvd (marker_pos hr hB i)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_scale _ _) _) _)
    exact le.trans (Nat.le_mul_of_pos_right _ ((mem_positiveTuples.mp hf i).2.2 _ ha))

/-- With Z, remove the shift used by the common equal-cycle normalizer
and put the known internal factor into the numerator. -/
def Mode.restoreLayer : Mode → ℕ → ℕ → ℕ → ℕ → ℕ
  | .all, _, _, _, value => value
  | .cross, n, c, m, value => value * 2^(n/2) / 2^(c*(m/2))

private theorem restore_selected (w : Mode) (hr : 0 < r) (hB : 0 < B)
    (sb : ∀ i, S i ≤ B) (kb : ∀ i, K i ≤ B) :
    let V := volume (classMarker r B) S
    let c := ∑ i, K i
    let m := period r B
    let d := requestedLoss B K
    w.restoreLayer V c m (layerCount w V c m d) = Capped.layerCount V c m d := by
  intro V c m d
  have h : layer V c m d = selected B S K := by
    ext s
    rw [mem_layer]
    exact and_iff_left_of_imp fun hs => (selected_shape hr hB sb kb hs).1
  unfold layerCount
  rw [h]
  change w.restoreLayer V c m _ = ∑ s ∈ selected B S K, M V s * fixedGraphs s
  cases w with
  | all => simp [Mode.restoreLayer, Mode.score, Mode.exponent, Mode.offset, fixedGraphs]
  | cross =>
    rw [Mode.restoreLayer]
    suffices (∑ s ∈ selected B S K, M V s * 2^Mode.cross.score m s) * 2^(V/2) =
        (∑ s ∈ selected B S K, M V s * fixedGraphs s) * 2^(c*(m/2)) by
      rw [this, Nat.mul_div_cancel _ (by positivity)]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨⟨hc, _⟩, hh⟩ := selected_shape hr hB sb kb hs
    change s.card = c at hc
    change H s = V/2 at hh
    simp only [Mode.score, Mode.exponent, Mode.offset, fixedGraphs, E, hc, hh, pow_add]
    ac_rfl

theorem decode_eq (w : Mode) (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (K : Fin r → ℕ) (A : Fin r × Fin r → ℕ) :
    let V := order B S K
    let c := cap B S K
    let m := period r B
    let d := loss B S K
    decode B S K A (w.restoreLayer V c m (layerCount w V c m d)) =
      positiveCell S K A := by
  intro V c m d
  rw [← ClassPairs.decode_eq hr hB sb K A]
  by_cases good : validSizes B S K
  · have kb (i) := (good i (mem_univ _)).1.trans (sb i)
    simp only [V, c, m, d, order, cap, loss, ite_eq_left good]
    rw [restore_selected w hr hB sb kb]
  · simp [decode, good]

end GraphCounting.Wilf.Appendix
