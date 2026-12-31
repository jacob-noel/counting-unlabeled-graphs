module

public import GraphCounting.Wilf.ClassCellLayer
import Mathlib.Tactic.Ring

/-! # The interaction exponent and the integer mass

The common factor L in every marker need not be coprime to the
quotients. For a pair of classes, cancel their common multiplier
before using coprimality. The remaining factors are powers of p and q.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset GraphCounting.Wilf.Membership

variable {r B : ℕ} {S K : Fin r → ℕ} {f : Fin r → Multiset ℕ}

private theorem scale_cross {a b : ℕ} {s t : Multiset ℕ}
    (pairs : ∀ x ∈ s, ∀ y ∈ t, Nat.gcd (a*x) (b*y) = Nat.gcd a b * Nat.gcd x y) :
    cross (dilate a s) (dilate b t) = Nat.gcd a b * cross s t := by
  have row (x : ℕ) (hx : x ∈ s) : gcdSum (a*x) (dilate b t) = Nat.gcd a b * gcdSum x t := by
    unfold gcdSum dilate
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl (pairs x hx))
  unfold cross dilate
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl row)

/-- Equation (4.4), multiplied by L. -/
theorem G_scaled (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) :
    G (pack univ (classMarker r B) f) = code (classMarker r B) (entry f) := by
  rw [← exponent_eq, exponent, pack, G_sum]
  simp only [G_dilate]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  apply scale_cross
  intro x hx y hy
  obtain ⟨px, bx⟩ := small_part hr hB sb hf i hx
  obtain ⟨py, by'⟩ := small_part hr hB sb hf j hy
  have hp := (rowPrime_spec hr hB).1
  have hq := (columnPrime_spec hr hB).1
  have pq := primes_lt hr hB
  have hij := (mem_filter.mp hj).2.le
  unfold classMarker
  rw [gcd_marker hp hq pq _ hij]
  exact gcd_scaled hp hq pq _ hij px bx py by'

/-- The marker itself is even, so all internal orbit contributions add
to half the prescribed volume. -/
theorem H_scaled (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) :
    H (pack univ (classMarker r B) f) = volume (classMarker r B) S / 2 := by
  have even (x : ℕ) (hx : x ∈ pack univ (classMarker r B) f) : 2 ∣ x := by
    obtain ⟨i, _, h⟩ := Multiset.mem_sum.mp hx
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
    have dvd : 2 ∣ scale r B :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _) _
  have size := (Capped.mem_layer.mp (pack_selected hr hB sb hf)).1
  apply Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0)
  rw [mul_comm, ← size, H, ← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum ((Multiset.map_congr (g := id) rfl
    fun x hx => Nat.mul_div_cancel' (even x hx)).trans (Multiset.map_id _))

theorem z_scaled (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) :
    z (pack univ (classMarker r B) f) =
      (∏ i, classMarker r B i ^ K i) * ∏ i, z (f i) := by
  rw [pack, z_sum, ← prod_mul_distrib]
  · exact prod_congr rfl fun i _ => by
      rw [z_dilate (marker_pos hr hB i), (mem_positiveTuples.mp hf i).2.1]
  · intro i _ j _ ne
    exact Multiset.disjoint_left.mpr fun hx hy => ne (marker_inj hr hB
      ((gcd_part hr hB sb hf i hx).symm.trans (gcd_part hr hB sb hf j hy)))

/-- Clear the factorial of the scaled size and the within-cycle power of two. -/
def normalizeLayer (B : ℕ) (S K : Fin r → ℕ) (value : ℕ) : ℕ :=
  let V := volume (classMarker r B) S
  ((∏ i, classMarker r B i ^ K i) * ∏ i, (S i).factorial) * value /
    (V.factorial * 2^(V/2))

private theorem scaled_type (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (hf : f ∈ positiveTuples S K) :
    let V := volume (classMarker r B) S
    let s := pack univ (classMarker r B) f
    ((∏ i, classMarker r B i ^ K i) * ∏ i, (S i).factorial) * (M V s * fixedGraphs s) =
      (V.factorial * 2^(V/2)) * (2 ^ code (classMarker r B) (entry f) * ∏ i, M (S i) (f i)) := by
  intro V s
  obtain ⟨size, pos, _, _⟩ := Capped.mem_layer.mp (pack_selected hr hB sb hf)
  have hz : M V s * z s = V.factorial := M_mul_z (mem_partitions.mpr ⟨size, pos⟩)
  have product : (∏ i, M (S i) (f i)) * (∏ i, z (f i)) = ∏ i, (S i).factorial := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨vol, _, hp⟩ := mem_positiveTuples.mp hf i
    exact M_mul_z (mem_partitions.mpr ⟨vol, hp⟩)
  have he : fixedGraphs s = 2^code (classMarker r B) (entry f) * 2^(V/2) := by
    rw [fixedGraphs, E, G_scaled hr hB sb hf, H_scaled hr hB sb hf, pow_add]
  rw [← product, ← hz, z_scaled hr hB sb hf, he]
  ring

/-- The recovered integer contains the contributions of all positive
tuples. The position of a tuple is its scaled pair statistic. -/
theorem normalizeLayer_eq (hr : 0 < r) (hB : 0 < B)
    (sb : ∀ i, S i ≤ B) (kb : ∀ i, K i ≤ B) :
    normalizeLayer B S K
        (Capped.layerCount (volume (classMarker r B) S) (∑ i, K i) (period r B) (requestedLoss B K)) =
      ∑ f ∈ positiveTuples S K, 2^code (classMarker r B) (entry f) * ∏ i, M (S i) (f i) := by
  let V := volume (classMarker r B) S
  symm
  apply Nat.eq_div_of_mul_eq_left (by positivity : V.factorial * 2^(V/2) ≠ 0)
  rw [mul_comm _ (V.factorial * 2^(V/2)), Capped.layerCount, mul_sum, mul_sum]
  apply sum_nbij' (pack univ (classMarker r B)) (divideClasses B)
  · exact fun _ hf => pack_selected hr hB sb hf
  · exact fun _ hs => divide_mem hr hB sb kb hs
  · exact fun _ hf => divide_pack hr hB sb hf
  · exact fun _ hs => pack_divide hr hB kb hs
  · exact fun _ hf => (scaled_type hr hB sb hf).symm

end GraphCounting.Wilf.Markers.ClassPairs
