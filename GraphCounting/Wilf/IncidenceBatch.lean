module

public import GraphCounting.Complexity.BatchList
public import GraphCounting.Wilf.IncidenceList
public import GraphCounting.Wilf.IncidenceTable
public import GraphCounting.Wilf.IncidenceVector

/-! # Summing the rows indexed by the list of Theorem 6.1

The list is formed before the oracle is consulted. The sum and the
final factorial division work for any target. In the graph reduction
we also keep the bound on the order of each request.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Turing.MultiTapeTM ComputableInPolyTime PrimeSearch

section Composition

variable {X Y : Type} {src : X ↪ List Bool} {dst : Y ↪ List Bool}
    {F : X → ℕ} {g : Y → ℕ} {inputs : ℕ → List X} {d f total : ℕ → ℕ}

/-- The graph proof uses the same list decoder on the selected rows. -/
def sumRows (hp : ComputableInPolyTime inputs encUnary (encList src))
    (r : Batch src dst F g) :
    Batch encUnary dst (fun n => ((inputs n).map F).sum) g :=
  (r.rows hp).sum

/-- In (6.1) the multiplicity depends only on the order of the table.
Dividing it out changes neither the requests nor their bit bounds. -/
def divideFactorial (hd : ComputableInPolyTime d encUnary encUnary)
    (count : ∀ n, total n = (d n).factorial * f n) (r : Batch encUnary dst total g) :
    Batch encUnary dst f g where
  queries := r.queries
  width := r.width
  decode p := r.decode p / (d p.1).factorial
  queries_poly := r.queries_poly
  width_poly := r.width_poly
  decode_poly := binary_div' r.decode_poly (binary_factorial.comp (hd.comp (fst _ _)))
  size := r.size
  correct n := by rw [r.correct, count, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

end Composition

section FullTable

open Support Support.IncidenceVector

/-- One entry of the table of §5, on the subsets of a ground set of
size d. The coordinate set includes every union of pair letters. -/
noncomputable def incidenceEntry (A : Fin 4 → Type) [∀ j, Fintype (A j)]
    (d : ℕ) (v : Index A → ℕ) : ℕ :=
  Nat.card {a : Assignment (Fin d) A // (fun i => quantity a (what i)) = v}

/-- Lemma 5.1. List the entire box once, including unrealized vectors.
The values are returned in the same order by one nonadaptive batch
to the unary encoding of N! F(N,C). Below order six the list is empty. -/
theorem full_incidence_table (A : Fin 4 → Type) [∀ j, Fintype (A j)] [Unique (A 0)] :
    ∃ L : ℕ → List (Index A → ℕ),
      ComputableInPolyTime L encUnary (encList (encPi encUnary)) ∧
      (∀ d, (L d).Nodup ∧ ∀ v, v ∈ L d ↔ 6 ≤ d ∧ ∀ i, v i ≤ d^6) ∧
      (∀ d ≥ 6, ∀ v ∉ L d, incidenceEntry A d v = 0) ∧
      Nonempty (BatchList encUnary encUnary
        (fun d => (L d).map (incidenceEntry A d)) Capped.unaryCount) := by
  classical
  let := colourOrder A
  let test (d : ℕ) (_ : Index A → ℕ) := decide (6 ≤ d)
  have accept : ComputableInPolyTime (Function.uncurry test)
      (encProd encUnary (encPi encUnary)) encBool :=
    unary_le' (const 6) (fst _ _)
  obtain ⟨L,time,spec⟩ := IncidenceList.enumerate (size := id) id' accept
  have mem (d v) : v ∈ L d ↔ 6 ≤ d ∧ ∀ i, v i ≤ d^6 := by
    rw [← List.mem_toFinset, (spec d).2]
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, id_eq,
      Nat.lt_succ_iff, test, decide_eq_true_eq, and_comm]
  refine ⟨L,time,fun d => ⟨(spec d).1,mem d⟩,?_,?_⟩
  · intro d hd v hv
    rw [incidenceEntry, ← table_assignments (by omega : 0 < d) (what (A := A)), table,
      card_eq_zero, eq_empty_iff_forall_notMem]
    intro a ha
    have same := of_decide_eq_true (mem_filter.mp ha).2.2
    apply hv
    exact (mem d v).mpr ⟨hd,fun i => by
      rw [← same]
      exact quantity_le (by omega) _ _⟩
  · obtain ⟨t⟩ := UnaryPair.tuple (Index A)
    obtain ⟨r,_⟩ := unary_table_batch (what (A := A)) t
    let inputs (d : ℕ) := (L d).map fun v => t.code (d,v)
    have packed : ComputableInPolyTime inputs encUnary (encList encUnary) :=
      mapWithInput time t.write
    let entry (y : ℕ) := table (max 1 (t.code.symm y).1) (what (A := A)) (t.code.symm y).2
    have eq : (fun d => (inputs d).map entry) = fun d => (L d).map (incidenceEntry A d) := by
      funext d
      simp only [inputs, List.map_map, Function.comp_def, entry, Equiv.symm_apply_apply]
      apply List.map_congr_left
      intro v hv
      have h := ((mem d v).mp hv).1
      rw [max_eq_right (by omega : 1 ≤ d)]
      exact table_assignments (by omega) _ _
    rw [← eq]
    exact ⟨(UnaryPair.batch r).rows packed⟩

end FullTable

variable {α : Type} [Fintype α] {budget : ℕ → ℕ} {F : ℕ × (α → ℕ) → ℕ}
    {L : ℕ → List (α → ℕ)}

theorem Bounded.sum_rows (hl : ComputableInPolyTime L encUnary (encList (encPi encUnary)))
    (h : Bounded (encProd encUnary (encPi encUnary)) (fun _ => True) (budget ∘ Prod.fst) F) :
    Bounded encUnary (fun _ => True) budget (fun y => ((L y).map fun v => F (y,v)).sum) := by
  obtain ⟨r, bounds⟩ := h
  let inputs (y : ℕ) := (L y).map (fun i => (y, i))
  have hp : ComputableInPolyTime inputs encUnary (encList (encProd encUnary (encPi encUnary))) :=
    mapWithInput hl id'
  have eq : (fun y => ((inputs y).map F).sum) =
      fun y => ((L y).map fun v => F (y,v)).sum := by
    simp only [inputs, List.map_map, Function.comp_def]
  rw [← eq]
  refine ⟨sumRows hp r, ?_⟩
  intro y _ z hz
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact bounds _ trivial z hz

variable {ι : Type} [Fintype ι] [LinearOrder ι] {tier : ι → Fin 4}
    {d : ℕ → ℕ} {test : ℕ → (α → ℕ) → Bool}

set_option maxHeartbeats 600000 in
/-- The occurrence counts for all of the selected vectors, including
unrealized ones, add up to the required number of labelings. -/
theorem incidence_batch (what : α → Statistic tier)
    (hd : ComputableInPolyTime d encUnary encUnary) (pos : ∀ n, 0 < d n)
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd encUnary (encPi encUnary)) encBool) :
    Bounded encUnary (fun _ => True) (fun n => capBound (Fintype.card ι) (d n))
      (fun n => (familyLabels (d n) what (test n)).card) := by
  classical
  obtain ⟨E,time,spec⟩ := IncidenceList.enumerate hd ht
  have rows := table_batch what (hd.comp (fst encUnary (encPi (Index := α) encUnary)))
    (fun x => pos x.1) (snd encUnary (encPi (Index := α) encUnary))
  have eq (n : ℕ) : ((E n).map (table (d n) what)).sum =
      (familyLabels (d n) what (test n)).card := by
    rw [← List.sum_toFinset _ (spec n).1, (spec n).2, table_sum (pos n)]
  have result := Bounded.sum_rows (F := fun q => table (d q.1) what q.2)
    (budget := fun n => capBound (Fintype.card ι) (d n)) time rows
  simp only [eq] at result
  exact result

end GraphCounting.Wilf.Query
