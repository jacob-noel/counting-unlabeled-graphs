module

public import GraphCounting.Wilf.DegreeCycleFactors

/-! # Computing the prefix sums of Lemma 10.1

The graph order determines the grid, the row tuple and the range of
cycle lengths. The degree mask is a separate input. In §10.2 it may
have D+1 entries, while the application in §11 uses just n.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Fourier.Machine LocalDivision.Unrestricted Coloring
open GraphCounting.Wilf.Membership (M partitions)
open Turing.MultiTapeTM ComputableInPolyTime

/-- Hᵣ in (10.2). Set the cost variable to one so that each selected
degree contributes its coefficient, with no remaining cost weight. -/
def selectedSeries (m : ℕ) (bits : List Bool) (ys : List ℕ) (r : ℕ) : Word :=
  joinedSeries m bits ys r (codec.nat m 1)

def selectedPrefix (m : ℕ) (bits : List Bool) (ys u : List ℕ) : Word :=
  Column.evaluate codec m (N m) (codec.nat m 1) (selectedSeries m bits ys) u

section Correctness

variable (m : ℕ) (bits : List Bool) (y : Tuple (N m) (ZMod (Fourier.Machine.H m)))

theorem selectedSeries_eq {r : ℕ} (hr : 0 < r) :
    selectedSeries m bits ((List.ofFn y).map ZMod.val) r =
      enc m (select (g m) (allowedSet bits) (series (g m) (Fourier.Machine.z m) y) r 1) := by
  rw [selectedSeries, show codec.nat m 1 = enc m 1 by rw [codec.nat_eq, Nat.cast_one],
    joinedSeries_eq m y bits rfl hr]
  simp only [one_pow, mul_one, Insertion.Cost.sum_weight]

/-- The value in the truncated ring, before either multiplying by a row
kernel or projecting to a residue. This includes infeasible prefixes. -/
theorem selectedPrefix_eq (u : List (Fin (N m+1))) (le : u.length ≤ N m) :
    selectedPrefix m bits ((List.ofFn y).map ZMod.val) (u.map Fin.val) =
      enc m (∑ s ∈ partitions (N m) with s.filter (· ≤ u.length) = typePrefix u,
        (M (N m) s : Value m) *
          Coloring.cycleProduct (fun r =>
            select (g m) (allowedSet bits) (series (g m) (Fourier.Machine.z m) y) r 1) s) := by
  rw [selectedPrefix, codec.nat_eq, Nat.cast_one,
    Column.evaluate_prefix codec _ _ _ (fun _ hr _ => selectedSeries_eq m bits y hr) u le, one_mul]

/-- Every S in Lemma 10.1 has a description of the stated width. -/
theorem selectedMask (S : Finset ℕ) (hs : ∀ s ∈ S, s ≤ Fourier.Machine.D m) :
    ∃ bits : List Bool, bits.length = Fourier.Machine.D m+1 ∧ allowedSet bits = S := by
  refine ⟨(List.range (Fourier.Machine.D m+1)).map (fun i => decide (i ∈ S)), by simp, ?_⟩
  ext i
  rw [allowedSet, Finset.mem_filter, Finset.mem_range, List.length_map, List.length_range]
  by_cases h : i < Fourier.Machine.D m+1
  · simp [h]
  · simp [h, show i ∉ S from fun e => h (Nat.lt_succ_of_le (hs i e))]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m r : X → ℕ}
    {bits : X → List Bool} {ys u : X → List ℕ}

theorem selectedSeries_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary) :
    ComputableInPolyTime (fun x => selectedSeries (m x) (bits x) (ys x) (r x)) src encWord :=
  joinedSeries_time hm hb hy hr (codec.nat_poly hm (const 1))

theorem selectedPrefix_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => selectedPrefix (m x) (bits x) (ys x) (u x)) src encWord := by
  have x := fst src encUnary
  exact Column.evaluate_poly codec hm (order_time.comp hm) (codec.nat_poly hm (const 1))
    (H := fun i => selectedSeries (m i) (bits i) (ys i))
    (selectedSeries_time (hm.comp x) (hb.comp x) (hy.comp x) (snd src encUnary)) hu

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
