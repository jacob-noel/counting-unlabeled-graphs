module

public import GraphCounting.Wilf.LayerFamilies
public import GraphCounting.Wilf.LayerBatch

/-!
# The incidence data exposed by a numerical record

The population, containment and overlap tests are evaluated directly
on the record. Their specifications quantify over the actual supports
of any placed tuple with that record. In particular these are valid
tests for the outer cell aggregation, where the tuple is unavailable.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch.Record

open Finset Markers Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [Fintype ι] [LinearOrder ι]

def population (I : Finset ι) (r : Record ι) : ℕ :=
  ∑ i ∈ I, counts r i

/-- Containments from a group in tier `j` to a higher tier. -/
def containment (n j : ℕ) (I J : Finset ι) (r : Record ι) : ℕ :=
  readContain n j I J (sizes r) (matrix r)

/-- Unordered pairs of distinct intersecting edges in the selected group. -/
def overlap (n : ℕ) (I : Finset ι) (r : Record ι) : ℕ :=
  readOverlap n I (matrix r)

section Correctness

variable {n : ℕ} {f : ι → Multiset ℕ} {tier : ι → Fin 4}
  {I J : Finset ι} {j k : Fin 4}

theorem population_eq (place : placed n tier f) (hj : 0 < j) (hi : I ⊆ group tier j) :
    population I (ofTuple f) = (family n j.val f I).card :=
  (place.family_card hj hi).symm

theorem containment_eq (hn : 0 < n) (place : placed n tier f)
    (large : ∀ i, ∀ x ∈ f i, 2 ≤ x) (hj : 0 < j) (hjk : j < k)
    (hi : I ⊆ group tier j) (hJ : J ⊆ group tier k) :
    containment n j.val I J (ofTuple f) =
      ((family n j.val f I ×ˢ family n k.val f J).filter fun z => z.1 ⊆ z.2).card := by
  have hf := mem_members.mpr (show ofTuple f = ofTuple f ∧ _ from ⟨rfl, large⟩)
  obtain ⟨ht, ha⟩ := mem_filter.mp hf
  exact readContain_eq hn ha ht (show 1 ≤ j.val from hj) hjk (show k.val ≤ 3 by omega)
    (family_subset _ _ _ _) (family_subset _ _ _ _) (place.family_eq hj hi)
    (place.family_eq (hj.trans hjk) hJ)

theorem overlap_eq (hn : 0 < n) (place : placed n tier f) (hi : I ⊆ group tier 2) :
    overlap n I (ofTuple f) =
      ((comparisonsWithin (family n 2 f I)).filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  have ha := (eq_iff.mp (rfl : ofTuple f = ofTuple f)).2.2
  exact readOverlap_eq hn ha (family_subset n 2 f I)
    (place.family_eq (a := 2) (by decide) hi)

theorem twice_overlap_eq (hn : 0 < n) (place : placed n tier f) (hi : I ⊆ group tier 2) :
    2 * overlap n I (ofTuple f) =
      ((family n 2 f I).offDiag.filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  have ha := (eq_iff.mp (rfl : ofTuple f = ofTuple f)).2.2
  exact twice_readOverlap_eq hn ha (family_subset n 2 f I)
    (place.family_eq (a := 2) (by decide) hi)

end Correctness

section Time

variable {Y : Type} {src : Y ↪ List Bool} {n : Y → ℕ} {r : Y → Record ι}

@[fun_prop] theorem population_poly (hr : ComputableInPolyTime r src (encPi encUnary))
    (I : Finset ι) :
    ComputableInPolyTime (fun y => population I (r y)) src encUnary :=
  sum_poly I (a := fun y => counts (r y)) (counts_poly hr)

@[fun_prop] theorem containment_poly (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src (encPi encUnary)) (j : ℕ) (I J : Finset ι) :
    ComputableInPolyTime (fun y => containment (n y) j I J (r y)) src encUnary :=
  readContain_poly (S := fun y => sizes (r y)) (A := fun y => matrix (r y))
    hn (fun a _ => matrix_poly hr a) (sizes_poly hr) j I J

@[fun_prop] theorem overlap_poly (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src (encPi encUnary)) (I : Finset ι) :
    ComputableInPolyTime (fun y => overlap (n y) I (r y)) src encUnary :=
  readOverlap_poly (A := fun y => matrix (r y)) hn (fun a _ => matrix_poly hr a) I

end Time
end GraphCounting.Wilf.PrimeSearch.Record
