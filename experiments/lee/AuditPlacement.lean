import Specification
import Mathlib.Data.Nat.Size
import DegreeTheorems
import FixedDegree
import StageOrder
import GraphIso.Solver.ValenceBounded
import Lean.Util.CollectAxioms

/-! # Check the allowed-degree theorem and its corollaries

Trace the counting and bit-time proofs from the same membership theorem.
Check the underlying canonizer and labeling algorithm independently.
-/

open Lean GraphCounting.Wilf.Degrees.Bounded

section MaskTest

open GraphCounting.Wilf Turing.MultiTapeTM
open scoped Classical

-- State the counts directly on the quotient used by the public specification.
-- A class is counted precisely when every representative passes the test.
private noncomputable def classes (n : ℕ) (S : ℕ → Prop) : ℕ :=
  Nat.card {q : Quotient (UnlabelledGraphs.isomorphism n) //
    ∀ G : SimpleGraph (Fin n), Quotient.mk _ G = q → ∀ v, S (G.degree v)}

private theorem classes_eq (n : ℕ) (S : ℕ → Prop) : classes n S = Degrees.count n S := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  induction q using Quotient.inductionOn with
  | _ G =>
    constructor
    · exact fun h => h G rfl
    · intro h H eq
      obtain ⟨e⟩ := Quotient.exact eq
      exact (Degrees.passes_iff S e).mpr h

-- Theorem 1.3. A single polynomial and a single verifier serve all masks.
example : ∃ (b : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encProd encBits encBits) encBool ∧
    ∀ mask : List Bool,
      classes mask.length (fun d => mask[d]? = some true) =
      (Finset.univ.filter fun w : Fin (b.eval mask.length) → Bool =>
        V (mask, List.ofFn w) = true).card := by
  obtain ⟨b,V,time,count⟩ := allowed_degrees
  refine ⟨b,V,time,fun mask => ?_⟩
  rw [classes_eq]
  exact count mask

-- Corollary 1.4. The degree bound is input to the verifier.
example :
    (fun p : ℕ × ℕ => classes p.1 (· = p.2)) ∈ Cslib.Complexity.SharpP (encProd encUnary encUnary) ∧
    (fun p : ℕ × ℕ => classes p.1 (· ≤ p.2)) ∈ Cslib.Complexity.SharpP (encProd encUnary encUnary) := by
  simp only [classes_eq]
  exact ⟨degree_counts.1, degree_counts.2.1⟩

-- Corollary 1.5. Use addition to check the first difference in ℕ
-- without truncation. Test nonadaptivity using the public relation.
example :
    let a := fun n => classes n (0 < ·)
    a 0 = 1 ∧ (∀ n, a (n+1) + UnlabelledGraphs.u n = UnlabelledGraphs.u (n+1)) ∧
      a ∈ UnlabelledGraphs.SharpP₁ ∧
      ∀ f ∈ UnlabelledGraphs.SharpP₁, UnlabelledGraphs.Reduces f a := by
  simp only [classes_eq]
  obtain ⟨zero,_,mem,hard⟩ := first_difference
  refine ⟨zero,fun n => (u_succ n).symm,mem,?_⟩
  intro f hf
  obtain ⟨r⟩ := hard f hf
  obtain ⟨p,width⟩ := r.width_poly.polyBounded_length.exists_polynomial
  refine ⟨r.queries,r.decode,p,r.queries_poly,r.decode_poly,?_,r.correct⟩
  intro n q hq
  have bound : r.width n ≤ p.eval n := by simpa using width n
  simpa only [noIsolates, encNat_apply, Nat.size_eq_bits_len] using (r.size n q hq).trans bound

end MaskTest

private def used (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := [root]
  let mut seen := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.checked.get.find? name | continue
    let some value := info.value? (allowOpaque := true) | continue
    for dep in value.getUsedConstants do
      if [`Placement, `GraphCounting,
          `GraphIso, `Turing.TM2, `_private].any
          (·.isPrefixOf dep) then
        todo := dep :: todo
  return seen

private def requireProof (root : Name) (required : List Name) : Elab.Command.CommandElabM Unit := do
  let seen := used (← getEnv) root
  for name in required do
    unless seen.contains name do throwError m!"Missing dependency {name} for {root}"
  logInfo m!"{root} reaches all {required.length} required dependencies."

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``GraphCounting.Wilf.allowed_degrees, ``GraphCounting.Wilf.degree_counts,
      ``GraphCounting.Wilf.first_difference, ``regular_fixed, ``maximumDegree_fixed, ``restricted_mem, ``allowed_of_large, ``allowed_of_table,
      ``allowed_of_descriptions, ``Placement.simpleForm_poly,
      ``Placement.graph_poly, ``bounded_count, ``Placement.graph_eq_iff, ``Placement.labeling_coset_poly, ``Placement.label_poly, ``Placement.select_iff,
      ``Placement.label_coset, ``Placement.Stage.stage_poly, ``Placement.Layer.layer_poly, ``Placement.Rooted.uniform_calls,
      ``Placement.Stage.normalized,
      ``Placement.Stage.placement_valid, ``Placement.Stage.code_iff_relabels,
      ``Placement.Stage.stabilizer_eq, ``Placement.Stage.code_iff, ``Placement.Stage.Relabels.invariant,
      ``GraphIso.Graph.gi_bounded_all_simpleGraph'] do
    let extra := (← collectAxioms name).filter fun ax => !allowed.contains ax
    unless extra.isEmpty do throwError m!"Unexpected axioms in {name}: {extra}"
  requireProof ``GraphCounting.Wilf.degree_counts
    [``GraphCounting.Wilf.allowed_degrees, ``GraphCounting.Wilf.degree_counts_of_allowed]
  requireProof ``GraphCounting.Wilf.first_difference
    [``GraphCounting.Wilf.allowed_degrees, ``GraphCounting.Wilf.first_difference_of_allowed,
     ``GraphCounting.Wilf.noIsolates_hard, ``GraphCounting.Wilf.graph_hard]
  requireProof ``GraphCounting.Wilf.allowed_degrees [
    ``allowed_of_descriptions, ``restricted_mem, ``Placement.simpleForm_poly,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.uniform,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.describes,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.signed_invalid,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.signed_pack,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.label_fits,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.short_fits,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.rank_bounds,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode.padded_fits,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.selectedPrefix_eq,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.selectedPrefix_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.reservation_codes,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_copy,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_copy,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_copy,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_copy,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_copy,
    ``GraphCounting.Wilf.Insertion.Cost.doubleMean_prefix,
    ``GraphCounting.Wilf.Insertion.Cost.doubleMean_cycles,
    ``GraphCounting.Wilf.LocalDivision.Determinant.compute_poly,
    ``GraphCounting.Wilf.LocalDivision.Reader.Codes.count_eq]
  requireProof ``regular_fixed [``restricted_mem]
  requireProof ``maximumDegree_fixed [``restricted_mem]
  requireProof ``allowed_of_descriptions [
    ``allowed_of_table, ``GraphCounting.Wilf.Degrees.Ready.reservation,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.reservation_codes,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.readPosition_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.positionValid_iff,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.positionValid_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.inputWeight_spec,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.inputWeight_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.patternValue_eq,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.patternValue_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.standard_iff,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.readFloor_eq,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.unpack_time,
    ``GraphCounting.Wilf.Degrees.Reflection.Machine.visits_forward,
    ``GraphCounting.Wilf.Degrees.Reflection.Machine.checkedRestore_time,
    ``GraphCounting.Wilf.Degrees.Reserve.Machine.wordBits_time]
  requireProof ``allowed_of_table [
    ``allowed_of_large, ``restricted_mem, ``GraphCounting.Wilf.Degrees.readLarge_mem,
    ``GraphCounting.Wilf.Degrees.readLarge_eq, ``GraphCounting.Wilf.Degrees.Ready.window,
    ``GraphCounting.Wilf.LocalDivision.Reader.Codes.count_eq,
    ``GraphCounting.Wilf.LocalDivision.Reader.Uniform.verify_poly]
  requireProof ``allowed_of_large [``restricted_mem, ``Machine.smallMask_poly]
  requireProof ``restricted_mem [
    ``bounded_count, ``test_count, ``test_time, ``test_eq,
    ``Machine.smallMask_iff, ``Machine.smallMask_poly,
    ``Machine.inputBoard_eq, ``Machine.inputBoard_time,
    ``Machine.matrixBits_eq, ``Machine.matrixBits_time,
    ``Machine.passes_iff, ``Machine.passes_time, ``within_of_passes,
    ``Machine.recover_eq, ``Machine.recover_time,
    ``Machine.masked_board, ``Machine.masked_time,
    ``Machine.leafBoard_spec, ``Machine.leafBoard_time,
    ``Machine.unleaf_board, ``Machine.unleaf_time, ``decode_same,
    ``Placement.simpleForm_poly, ``Placement.boardRuns, ``Placement.graphRuns,
    ``Placement.Rooted.formRuns, ``Placement.Layer.run, ``Placement.label_coset,
    ``GraphIso.Luks.luksEntry_spec, ``GraphIso.Sims.ssImpl_implements,
    ``GraphIso.TM.main_tm, ``Turing.TM2.run_polyTime]
  requireProof ``Placement.simpleForm_poly [
    ``Placement.boardSer_poly, ``Placement.boardRead_poly, ``Placement.boardRead_ser,
    ``Placement.boardSer_length, ``Placement.wf_boardProg, ``Placement.run_boardInput,
    ``Placement.run_boardOutput, ``Placement.graphRuns, ``Placement.BitTime.program]
  requireProof ``Placement.graph_poly [
    ``Placement.graph_poly_of_program, ``Placement.graphRuns, ``Placement.wf_graphProg,
    ``Placement.graph_length_lower, ``Placement.graph_length_upper, ``Placement.graph_sound]
  requireProof ``Placement.graphRuns [
    ``Placement.Components.run_assembleProg, ``Placement.Components.run_sortedProg,
    ``Placement.Components.run_formsProg, ``Placement.connectedRuns,
    ``Placement.run_argminGraphProg, ``Placement.run_standardProg,
    ``Placement.candidatesRuns, ``Placement.candidateRuns,
    ``Placement.Rooted.run_arrangeProg, ``Placement.Rooted.formRuns,
    ``Placement.Rooted.run_initialProg, ``Placement.Rooted.run_advanceProg,
    ``Placement.Rooted.run_labelProg, ``Placement.Rooted.run_readTransport,
    ``Placement.Stage.run_newOrderProg, ``Placement.Stage.run_placeProg,
    ``Placement.Rooted.uniform_calls]
  requireProof ``bounded_count [
    ``project_bijective, ``representative_iso, ``representative_same, ``decode_spec,
    ``encode_iff, ``encode_bound, ``Placement.simple_same, ``Placement.graph_eq_iff,
    ``Placement.componentForm_sound, ``Placement.componentForm_invariant,
    ``Placement.connected_sound, ``Placement.connected_same, ``Placement.Rooted.edge_same,
    ``Placement.sorted_same, ``Placement.Rooted.layers_correct, ``Placement.Rooted.form_same,
    ``Placement.rootGens_spec, ``Placement.Stage.advance_same, ``Placement.Stage.next_edges,
    ``Placement.Stage.nextGenerators_spec, ``Placement.Stage.stabilizer_HR,
    ``Placement.Stage.newOrder_perm, ``Placement.Stage.Relabels.invariant,
    ``Placement.label_coset, ``Placement.select_iff, ``Placement.visit_stable]
  requireProof ``Placement.labeling_coset_poly [``Placement.recover, ``Placement.solve_short]
  requireProof ``Placement.Stage.stage_poly [
    ``Placement.label_poly, ``Placement.labelData_spec, ``Placement.label_bound,
    ``Placement.Machine.run_label_le, ``Placement.Machine.run_labelEntry,
    ``Placement.Machine.run_selectEntry, ``Placement.Machine.run_combined,
    ``Placement.Machine.run_combine, ``Placement.Machine.run_pass, ``Placement.Machine.uses_solver,
    ``Placement.minimumProg_spec, ``Placement.cutProg_spec, ``Placement.liftSolver_cost,
    ``Placement.select_calls, ``Placement.visit_calls, ``Placement.visit_realizes,
    ``Placement.BitTime.program, ``Placement.input_bounds, ``Placement.answer_bound,
    ``GraphIso.Luks.luksEntry_spec, ``GraphIso.Luks.primBounded_of_boundedSections,
    ``GraphIso.Sims.ssImpl_implements, ``GraphIso.TM.main_tm, ``Turing.TM2.run_polyTime]
  requireProof ``Placement.Rooted.uniform_calls [``Placement.Layer.run, ``Placement.Rooted.layers_correct,
    ``Placement.Rooted.run_lift, ``Placement.run_relabelProg, ``Placement.Stage.nextGenerators_length,
    ``GraphIso.Graph.Valence.RunsWithin.stepOutProg]
  requireProof ``Placement.Layer.layer_poly [``Placement.Layer.run, ``Placement.boundedSections_edge,
    ``Placement.Machine.run_label_le, ``Placement.Stage.result_bound,
    ``GraphIso.Graph.Valence.RunsWithin.stepInputProg, ``Placement.BitTime.program]
  requireProof ``Placement.Stage.code_iff_relabels [``Placement.Stage.Relabels.invariant,
    ``Placement.Stage.next_edges, ``Placement.Stage.normalized, ``Placement.Stage.ordered_parents]
  requireProof ``Placement.Stage.code_iff [``Placement.select_iff, ``Placement.visit_stable,
    ``Placement.pass_stable, ``Placement.Moved.pair, ``Placement.cut_same,
    ``Placement.kernel_eq, ``Placement.orderedBlocks_eq]
  requireProof ``Placement.Stage.Relabels.invariant [``Placement.Stage.code_iff,
    ``Placement.Stage.Relabels.carries, ``Placement.Stage.stabilizer_eq]
  requireProof ``Placement.Stage.normalized [``Placement.Stage.coset_iff,
    ``Placement.Stage.stabilizer_spec, ``Placement.label_coset]
