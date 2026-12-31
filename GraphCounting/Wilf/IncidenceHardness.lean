module

public import GraphCounting.Wilf.DiagonalBatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Hardness from recovery of the whole incidence table

For each fixed alphabet, the input order determines a list of vectors
and a single batch returning their counts. To answer a request for
one vector, use the same batch and look up its position. The search
in the index list and the extraction of the binary answer are both
charged to the decoder.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Turing.MultiTapeTM ComputableInPolyTime Support Support.IncidenceVector

/-- Any polynomial-time ordering covering the box of §5 suffices.
Repeated vectors and additional positions are harmless. -/
def RecoversIncidenceTables (g : ℕ → ℕ) : Prop :=
  ∀ (A : Fin 4 → Type) [∀ j, Fintype (A j)] [Unique (A 0)],
    ∃ L : ℕ → List (Index A → ℕ),
      ComputableInPolyTime L encUnary (encList (encPi encUnary)) ∧
      (∀ d ≥ 6, ∀ v, (∀ i, v i ≤ d^6) → v ∈ L d) ∧
      Nonempty (BatchList encUnary encUnary
        (fun d => (L d).map (incidenceEntry A d)) g)

theorem capped_recovers_tables : RecoversIncidenceTables Capped.unaryCount := by
  intro A finite unique
  obtain ⟨L,time,box,_,batch⟩ := full_incidence_table A
  exact ⟨L,time,fun d hd v hv => ((box d).2 v).mpr ⟨hd,hv⟩,batch⟩

private theorem lookup {I : Type} [DecidableEq I] (L : List I) (F : I → ℕ) (v : I)
    (outside : v ∉ L → F v = 0) :
    (L.map F).getD (L.idxOf v) 0 = F v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases member : v ∈ L
  · have lt := List.idxOf_lt_length_of_mem member
    rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
    rfl
  · rw [List.idxOf_eq_length member, List.getElem?_eq_none le_rfl, outside member]
    rfl

private theorem absent_entry {A : Fin 4 → Type} [∀ j, Fintype (A j)] [Unique (A 0)]
    {d : ℕ} (hd : 6 ≤ d) {v : Index A → ℕ} (outside : ¬ ∀ i, v i ≤ d^6) :
    incidenceEntry A d v = 0 := by
  classical
  rw [incidenceEntry, ← table_assignments (by omega : 0 < d) (what (A := A)), table,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have same := of_decide_eq_true (Finset.mem_filter.mp ha).2.2
  apply outside
  rw [← same]
  exact fun i => quantity_le (by omega) _ _

/-- Recover a unary-indexed entry without any prior entry oracle.
An absent index has a coordinate larger than the bound in §5. -/
theorem RecoversIncidenceTables.entries {g : ℕ → ℕ}
    (h : RecoversIncidenceTables g) : RecoversIncidence g := by
  classical
  intro A finite unique
  obtain ⟨L,time,cover,⟨r⟩⟩ := h A
  obtain ⟨t⟩ := UnaryPair.tuple (Index A)
  let order y := (t.code.symm y).1
  let vector y := (t.code.symm y).2
  let position y := (L (order y)).idxOf (vector y)
  let row y := ((L (order y)).map (incidenceEntry A (order y))).getD (position y) 0
  have hd : ComputableInPolyTime order encUnary encUnary := (fst _ _).comp t.read
  have hi : ComputableInPolyTime position encUnary encUnary :=
    (idxOf _).comp ((time.comp hd).prod ((snd _ _).comp t.read))
  refine ⟨t,row,⟨{
    queries y := r.queries (order y)
    width y := r.width (order y)
    decode p := (r.decode (order p.1,p.2)).getD (position p.1) 0
    queries_poly := r.queries_poly.comp hd
    width_poly := r.width_poly.comp hd
    decode_poly := listGetDWithInput
      (r.decode_poly.comp ((hd.comp (fst _ _)).prod (snd _ _))) (hi.comp (fst _ _)) 0
    size y := r.size (order y)
    correct y := by rw [r.correct]
  }⟩,?_⟩
  intro d hd v
  simp only [row,position,order,vector,Equiv.symm_apply_apply]
  apply lookup
  intro absent
  exact absent_entry hd fun inside => absent (cover d hd v inside)

/-- Theorem 6.1, with the hypothesis stated solely in terms of the
ordered lists of counts returned for each fixed alphabet. -/
theorem hard_of_full_tables {g : ℕ → ℕ} (h : RecoversIncidenceTables g) :
    ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f g) :=
  hard_of_incidence h.entries

end GraphCounting.Wilf.Query
