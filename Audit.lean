module

import GraphCounting
meta import GraphCounting
import Solution
import Lean.Util.CollectAxioms

/-! Run after building the project. Reject any extra axiom used transitively
by the listed statements. -/

open Lean GraphCounting

namespace UnlabelledGraphs


example : u ∈ SharpP₁ := membership
example : ∀ f ∈ SharpP₁, Reduces f u := hardness
example : u ∈ SharpP₁ ∧ ∀ f ∈ SharpP₁, Reduces f u := completeness
example : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ := wilf
example : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ := conjecture

end UnlabelledGraphs

section WilfTests

open Wilf Turing.MultiTapeTM

example : (fun n => n.factorial * u n) ∈ SharpP₁ := factorial_mul_u_mem
example : SharpP₁ ⊆ FP₁ → u ∈ FP₁ := u_mem_FP₁
example : TableHard Z := Z_hard
example (f : ℕ → ℕ) (hf : f ∈ SharpP₁) : Nonempty (Batch encUnary encUnary f u) :=
  graph_hard f hf
example : UnaryComplete (fun n => n.factorial * u n) := factorial_mul_u_complete
example : u ∈ FP₁ ↔ SharpP₁ ⊆ FP₁ := wilf_iff
example : ¬ W1 u ↔ ¬ SharpP₁ ⊆ FP₁ := no_W1_iff

example (allowed : R ∈ Cslib.Complexity.SharpP encBits) :
    noIsolates 0 = 1 ∧ (∀ n, u (n+1) = noIsolates (n+1) + u n) ∧ UnaryComplete noIsolates :=
  first_difference_of_allowed allowed
example {n : ℕ} (hn : 1 ≤ n) : noIsolates n = u n - u (n-1) := noIsolates_eq hn

-- Spell out both sides independently of the abbreviations in the graph branch.
example : ComputableInPolyTime (fun n => Nat.card (Quotient (graphIso n))) encUnary encNat ↔
    ∀ f ∈ Cslib.Complexity.SharpP encUnary, ComputableInPolyTime f encUnary encNat :=
  graph_quotient_iff

example (n : ℕ) (G H : SimpleGraph (Fin n)) :
    (graphIso n).r G H ↔ Nonempty (G ≃g H) := Iff.rfl

example (n : ℕ) : encUnary n = List.replicate n true ∧ encNat n = n.bits :=
  ⟨encUnary_apply n, encNat_apply n⟩

open Wilf.Capped in
example (n : ℕ) : F n n = (Nat.card (Quotient (graphIso n)) : ℚ) := full n

open Wilf.Capped in
example {m n j c : ℕ} (hm : 0 < m) (size : n + j = m*c) :
    (m : ℚ)^c * c.factorial / 2^(m * c.choose 2 + c * (m / 2)) * F n c =
      ∑ d ∈ Finset.range (m*c+1), row m j d c / 2^(c*d) := by
  simpa only [normalizer, Padding.reference, Nat.mul_zero, pow_zero, mul_one] using
    expansion hm size

open Wilf.Capped in
example {m d J : ℕ} (hm : 0 < m) (hd : d ≤ J) (j c : ℕ) :
    ((4*J).factorial : ℚ) * 2^(8*J^2) * row m j d c = (scaledRow J m j d c : ℚ) := by
  simpa only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using scale_row hm hd j c

open Wilf.Padding in
example {m k : ℕ} {s : Multiset ℕ} (hm : 0 < m)
    (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s) (hk : s.card ≤ k) (size : s.sum ≤ m*k) (t : ℕ) :
    4 * E (pad m t s) + 4 * t * (m*k - gcdSum m s) + k^2 ≤
      4 * reference m (t+k) + 2 * k :=
  residual_loss hm hs h hk size t

-- The cross-orbit inequality includes the entire padding term.
-- Singletons are legal and k may exceed the number of positive parts.
open Wilf.Padding in
example {m k : ℕ} {s : Multiset ℕ} (hm : 0 < m)
    (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s) (hk : s.card ≤ k) (size : s.sum ≤ m*k) (t : ℕ) :
    4 * G (pad m t s) + 4 * t * (m*k - gcdSum m s) + k^2 ≤
      4 * (m * (t+k).choose 2) + 2*k :=
  (residual_cross_loss hm hs h hk size t).trans (by omega)

-- Lemma 4.1 bounds every entry, even when an entire column is full.
open Wilf.Markers.ClassPairs in
example {r p q : ℕ} (c : Fin (r+1) → Fin (r+1) → ℕ)
    (hc : ∀ a b, c a b < p) (space : p ^ (r+1) < q) (i j : Fin (r+1)) :
    read p q (∑ a, ∑ b, c a b * p ^ a.val * q ^ b.val) i.val j.val = c i j :=
  read_two_bases c hc space i j

section MembershipTests

example : u ∈ SharpP₁ := u_mem
example : UnaryComplete u := u_complete

-- Expand the sequence and verifier semantics independently of the abbreviations.
example : (fun n => Nat.card (Quotient (graphIso n))) ∈ Cslib.Complexity.SharpP encUnary :=
  Wilf.u_mem
example : UnaryComplete (fun n => Nat.card (Quotient (graphIso n))) := Wilf.u_complete

-- One polynomial fixes the witness length on all graph orders.
example : ∃ (b : Polynomial ℕ) (V : ℕ × List Bool → Bool),
    ComputableInPolyTime V (encProd encUnary encBits) encBool ∧
    ∀ n, Nat.card (Quotient (graphIso n)) =
      (Finset.univ.filter fun w : Fin (b.eval n) → Bool => V (n, List.ofFn w) = true).card := by
  obtain ⟨b,V,time,count⟩ := Wilf.u_mem
  refine ⟨b,V,time,fun n => ?_⟩
  have h := count n
  rw [encUnary_apply, List.length_replicate] at h
  exact h

example : (fun n => Nat.card (Quotient (graphIso n))) ∈ Cslib.Complexity.SharpP encUnary ∧
    ∀ f ∈ Cslib.Complexity.SharpP encUnary,
      Nonempty (Batch encUnary encUnary f (fun n => Nat.card (Quotient (graphIso n)))) :=
  Wilf.u_complete

end MembershipTests

end WilfTests

/-! Executable controls, separate from the proofs and axiom audit. -/

private meta def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w => [false :: w, true :: w]

-- Exhaust the adjacency and permutation matrices at orders zero through two.
#guard Wilf.Certificate.verify (0, [])
#guard ((words 2).filter fun w => Wilf.Certificate.verify (1, w)).length == 1
#guard ((words 8).filter fun w => Wilf.Certificate.verify (2, w)).length == 4
#guard Wilf.factorialDecode (4, [264]) == 11

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``UnlabelledGraphs.membership, ``UnlabelledGraphs.hardness, ``UnlabelledGraphs.completeness,
    ``UnlabelledGraphs.wilf, ``UnlabelledGraphs.conjecture,
    ``Wilf.Capped.layersBatch_interval, ``Wilf.Capped.layersBatch_values,
    ``Wilf.Capped.mem_capTargets, ``Wilf.Capped.nodup_capTargets,
    ``Wilf.Capped.capsBatch_interval, ``Wilf.Capped.capsBatch_values,
    ``Wilf.Capped.packed_eq, ``Wilf.Capped.tail_lt_one, ``Wilf.Capped.scaledRow_lt,
    ``Wilf.Capped.decodeCap_eq, ``Wilf.Capped.decodeLayer_eq, ``Wilf.Capped.graph_bits,
    ``Wilf.Markers.ClassPairs.readPositive_eq, ``Wilf.Markers.singleton_sieve,
    ``Wilf.IncidenceList.enumerate, ``Wilf.Support.IncidenceVector.presentation,
    ``Wilf.Query.table_assignments, ``Wilf.Query.table_sum, ``Wilf.Query.incidence_batch,
    ``Wilf.Markers.ClassTable.mass, ``Wilf.Markers.ClassTable.denominator_pos,
    ``Wilf.Markers.ClassTable.full_table, ``Wilf.Query.full_incidence_table,
    ``Wilf.Query.hard_of_incidence, ``Wilf.Query.capped_recovers_tables, ``Wilf.Query.hard_of_full_tables,
    ``Wilf.Query.graph_batch, ``Wilf.Query.Interval.side, ``Wilf.Diagonal.valid_count,
    ``Wilf.Diagonal.compile, ``Wilf.HeadWindow.incidence_counts, ``Wilf.HeadWindow.presents, ``Wilf.Sweep.simulation,
    ``Wilf.Diagonal.Drawing.Tests.no_cycle, ``Wilf.Diagonal.Table.enumerate,
    ``Wilf.Windows.populationEquiv, ``Wilf.Degrees.burnside,
    ``Wilf.noIsolates_eq, ``Wilf.noIsolates_zero, ``Wilf.u_succ,
    ``Wilf.u_eq_sum, ``Wilf.regular_of_allowed,
    ``Wilf.maximumDegree_of_allowed, ``Wilf.noIsolates_of_allowed,
    ``Wilf.noIsolates_hard_of_batches, ``Wilf.UnaryPair.unary_count,
    ``Wilf.LocalDivision.Network.local_division_int, ``Wilf.LocalDivision.Network.carry_bound,
    ``Wilf.LocalDivision.Network.local_division, ``Wilf.LocalDivision.Network.count_positions,
    ``Wilf.LocalDivision.Reader.witnesses, ``Wilf.LocalDivision.Unrestricted.Floor.uniform,
    ``Wilf.LocalDivision.Unrestricted.Floor.count, ``Wilf.LocalDivision.Unrestricted.identity_room,
    ``Wilf.LocalDivision.Unrestricted.budget_bound, ``Wilf.LocalDivision.Unrestricted.Factors.code,
    ``Wilf.Insertion.cycle_insertion, ``Wilf.Insertion.symbol_product,
    ``Wilf.Insertion.fixed_graph_determinant, ``Wilf.Insertion.marked_sum,
    ``Wilf.Insertion.marked_prefix, ``Wilf.Fourier.symbol_mean,
    ``Wilf.Fourier.Grid.sum_gate, ``Wilf.Coloring.filter_palette,
    ``Wilf.Coloring.Palette.restrict, ``Wilf.Coloring.series_palette,
    ``Wilf.Coloring.selected_sum_zero, ``Wilf.LocalDivision.Unrestricted.Column.evaluate_prefix,
    ``Wilf.Degrees.Reserve.Machine.selectedSeries_eq, ``Wilf.Degrees.Reserve.Machine.selectedSeries_time,
    ``Wilf.Degrees.Reserve.Machine.selectedPrefix_eq, ``Wilf.Degrees.Reserve.Machine.selectedPrefix_time,
    ``Wilf.Degrees.Reserve.Machine.selectedMask,
    ``Wilf.FiniteGraphs.compareClass_iff, ``Wilf.FiniteGraphs.compareClass_time,
    ``Wilf.Coloring.sum_zero, ``Wilf.Fourier.determinant_fixed,
    ``Wilf.Fourier.palette, ``Wilf.Fourier.graph_positions,
    ``Wilf.Insertion.Cost.sum_sides, ``Wilf.Insertion.Cost.substitution,
    ``Wilf.Insertion.Cost.split_rows,
    ``Wilf.derangement_tables_complete, ``Wilf.Appendix.positive_D, ``Wilf.Appendix.positive_Z,
    ``Wilf.Query.diagonal_batch, ``Wilf.derangement_unary_complete,
    ``Wilf.LagrangeRows.read_falling, ``Wilf.Capped.carry_room,
    ``Wilf.Padding.residual_loss, ``Wilf.Padding.residual_cross_loss, ``Wilf.Appendix.score_loss,
    ``Wilf.FiniteGraphs.least_spec, ``Wilf.FiniteGraphs.count,
    ``Wilf.LocalDivision.Types.U_step, ``Wilf.LocalDivision.Types.prefix_sum,
    ``Wilf.LocalDivision.Unrestricted.Factors.column_value,
    ``Wilf.LocalDivision.Determinant.compute_eq, ``Wilf.LocalDivision.Determinant.compute_poly,
    ``Wilf.LocalDivision.Unrestricted.reader_count, ``Wilf.LocalDivision.Unrestricted.reader_uniform,
    ``Wilf.Fourier.Machine.grid_spec, ``Wilf.Fourier.Machine.efficient,
    ``Wilf.Fourier.Machine.realizes, ``Wilf.Fourier.Machine.residue_eq,
    ``Wilf.Fourier.Machine.uniform, ``Wilf.Fourier.Machine.count,
    ``Wilf.u_mem, ``Wilf.u_complete, ``Wilf.Insertion.Cost.join_cycle,
    ``Wilf.Insertion.Cost.cutoff_product, ``Wilf.Insertion.Cost.columns_zero,
    ``Wilf.Insertion.Strip.value_eq, ``Wilf.Insertion.Strip.input_sum,
    ``Wilf.Insertion.Strip.input_to_empty, ``Wilf.Insertion.Strip.join_prefix,
    ``Wilf.Insertion.Strip.Table.positions, ``Wilf.Insertion.Strip.Prefix.join,
    ``Wilf.Insertion.Strip.Prefix.count_retained, ``Wilf.Insertion.Strip.pattern_count,
    ``Wilf.Insertion.Strip.Table.copy_bits, ``Wilf.Insertion.Strip.Table.overhead_bound,
    ``Wilf.Insertion.Upper.proposition_12_2, ``Wilf.Insertion.Upper.log_positions,
    ``Wilf.Insertion.Upper.error_zero, ``Wilf.Insertion.Lower.Middle.floor_lower,
    ``Wilf.Insertion.Lower.Middle.test_large, ``Wilf.Insertion.Lower.test_poly,
    ``Wilf.Degrees.Reflection.invert_store, ``Wilf.Degrees.Reflection.Machine.send_time,
    ``Wilf.Degrees.Reflection.Machine.restore_time, ``Wilf.Degrees.Reflection.Machine.accepts_time,
    ``Wilf.Degrees.Reflection.Machine.hit_iff, ``Wilf.Degrees.Reflection.Machine.visits_forward,
    ``Wilf.Degrees.Reflection.Machine.checkedRestore_snd,
    ``Wilf.Degrees.Reflection.Machine.checkedRestore_time,
    ``Wilf.Degrees.Layout.Params.read_store, ``Wilf.Degrees.Layout.Machine.attach_time,
    ``Wilf.Degrees.Layout.Machine.middle_time, ``Wilf.Degrees.Reserve.rows_poly,
    ``Wilf.Degrees.Reserve.blockSize_poly, ``Wilf.Degrees.Reserve.inverse_eq,
    ``Wilf.Degrees.Reserve.unrank_eq, ``Wilf.Degrees.Binomial.rank_make,
    ``Wilf.Degrees.Binomial.makeGraph_time, ``Wilf.Degrees.Binomial.rankGraph_time,
    ``Wilf.Degrees.readBits_eq, ``Wilf.Degrees.large_window, ``Wilf.Degrees.Window.signed,
    ``Wilf.Degrees.Window.compare, ``Wilf.Degrees.Layout.Params.grid_fits,
    ``Wilf.Degrees.normalize, ``Wilf.Degrees.last_degree, ``Wilf.Degrees.mask_window,
    ``Wilf.Degrees.radius_time, ``Wilf.Degrees.orient_spec, ``Wilf.Degrees.orient_time,
    ``Wilf.Degrees.lastChoice_spec, ``Wilf.Degrees.lastChoice_time,
    ``Wilf.Degrees.prepare_spec, ``Wilf.Degrees.prepare_time, ``Wilf.Degrees.Ready.window,
    ``Wilf.Degrees.copyWidth_time, ``Wilf.Degrees.copyWidth_eq, ``Wilf.Degrees.reservedWidth_time,
    ``Wilf.Degrees.large_window_with_width, ``Wilf.Degrees.Ready.window_with_width,
    ``Wilf.Degrees.Ready.capacity,
    ``Wilf.Insertion.Strip.DP.count_eq,
    ``Wilf.Insertion.Strip.DP.state_bound,
    ``Wilf.Insertion.Strip.DP.count_time,
    ``Wilf.Degrees.Reserve.Machine.Catalog.counts,
    ``Wilf.Degrees.Reserve.Machine.scan_eq,
    ``Wilf.Degrees.Reserve.Machine.boardCount_eq,
    ``Wilf.Degrees.Reserve.Machine.boardRank_eq,
    ``Wilf.Degrees.Reserve.Machine.boardUnrank_eq,
    ``Wilf.Degrees.Reserve.Machine.boardRank_time,
    ``Wilf.Degrees.Reserve.Machine.boardUnrank_time,
    ``Wilf.Degrees.Reserve.Machine.paint_eq,
    ``Wilf.Degrees.Reserve.Machine.samePattern_iff,
    ``Wilf.Degrees.Reserve.Machine.degreeWord_position,
    ``Wilf.Degrees.Reserve.Machine.view_inj,
    ``Wilf.Degrees.Reserve.Machine.writeFloor_eq,
    ``Wilf.Degrees.Reserve.Machine.writeFloor_time,
    ``Wilf.Degrees.Reserve.Machine.readFloor_eq,
    ``Wilf.Degrees.Reserve.Machine.readFloor_time,
    ``Wilf.Degrees.Reserve.Machine.writeWord_eq,
    ``Wilf.Degrees.Reserve.Machine.writeWord_time,
    ``Wilf.Degrees.Reserve.Machine.readWord_eq,
    ``Wilf.Degrees.Reserve.Machine.readWord_time,
    ``Wilf.Degrees.Reserve.Machine.wordBits_eq,
    ``Wilf.Degrees.Reserve.Machine.wordBits_time,
    ``Wilf.Insertion.Strip.Table.type_rep,
    ``Wilf.Consecutive.lengths_order,
    ``Wilf.Consecutive.type_perm,
    ``Wilf.Consecutive.perm_val,
    ``Wilf.Consecutive.images_time,
    ``Wilf.Degrees.Reserve.Machine.validHeader_iff,
    ``Wilf.Degrees.Reserve.Machine.validHeader_time,
    ``Wilf.Degrees.Reserve.Machine.decode_headerWord,
    ``Wilf.Degrees.Reserve.Machine.position_bound,
    ``Wilf.Degrees.Reserve.Machine.positionWord_data,
    ``Wilf.Degrees.Reserve.Machine.positionData_inj,
    ``Wilf.Degrees.Reserve.Machine.positionWidth_time,
    ``Wilf.Degrees.Reserve.Machine.positionValid_iff,
    ``Wilf.Degrees.Reserve.Machine.positionValid_time,
    ``Wilf.Degrees.Reserve.Machine.writePosition_time,
    ``Wilf.Degrees.Reserve.Machine.readPosition_time,
    ``Wilf.Degrees.Reserve.Machine.reservation_codes,
    ``Wilf.Degrees.Reserve.Machine.inputWeight_spec,
    ``Wilf.Degrees.Reserve.Machine.standard_iff,
    ``Wilf.Degrees.Reserve.Machine.graphOK_iff,
    ``Wilf.Degrees.Reserve.Machine.graphCost_eq,
    ``Wilf.Degrees.Reserve.Machine.firstRows_iff,
    ``Wilf.Degrees.Reserve.Machine.typeMass_eq,
    ``Wilf.Degrees.Reserve.Machine.closingLengths_eq,
    ``Wilf.Degrees.Reserve.Machine.patternValue_eq,
    ``Wilf.Degrees.Reserve.Machine.otherPass_eq,
    ``Wilf.Degrees.Reserve.Machine.stripCount_eq,
    ``Wilf.Degrees.Reserve.Machine.stripRows_get,
    ``Wilf.Degrees.Reserve.Machine.starColumns_indexed,
    ``Wilf.Degrees.Reserve.Machine.rowCharge,
    ``Wilf.Degrees.Reserve.Machine.rowBlocks_perm,
    ``Wilf.Degrees.Reserve.Machine.isColumn_iff,
    ``Wilf.Degrees.Reserve.Machine.inputWeight_time,
    ``Wilf.Degrees.Reserve.Machine.graphOK_time,
    ``Wilf.Degrees.Reserve.Machine.typeMass_time,
    ``Wilf.Degrees.Reserve.Machine.firstRows_time,
    ``Wilf.Degrees.Reserve.Machine.patternValue_time,
    ``Wilf.Degrees.Reserve.Machine.rowBlocks_time,
    ``Wilf.Degrees.Reserve.Machine.isColumn_time,
    ``Wilf.Degrees.Reserve.Machine.count_time,
    ``Wilf.Degrees.Ready.reservation,
    ``Wilf.Degrees.Reserve.Machine.treeRead_iff,
    ``Wilf.Degrees.Reserve.Machine.patternTree_valid_iff,
    ``Wilf.Degrees.Reserve.Machine.countPrefix_eq,
    ``Wilf.Degrees.Reserve.Machine.retained_ranks,
    ``Wilf.Degrees.Reserve.Machine.language_prefix_unrank,
    ``Wilf.Degrees.Reserve.Machine.readPrefix_iff,
    ``Wilf.Degrees.Reserve.Machine.packedProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.legalParts_iff,
    ``Wilf.Degrees.Reserve.Machine.columnLegal_iff,
    ``Wilf.Degrees.Reserve.Machine.columnProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.outsideProduct_eq,
    ``Wilf.Insertion.Strip.Prefix.count_packed,
    ``Wilf.Insertion.Strip.wordCut_iff,
    ``Wilf.Insertion.Strip.headPrefix_iff,
    ``Wilf.Insertion.Strip.Prefix.countProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.prefixCountAt_eq,
    ``Wilf.Degrees.Reserve.Machine.word_parts_iff,
    ``Wilf.Degrees.Reserve.Machine.readPattern_iff,
    ``Wilf.Degrees.Reserve.Machine.writePattern_eq,
    ``Wilf.Degrees.Reserve.Machine.readPattern_rank,
    ``Wilf.Degrees.Reserve.Machine.completeWord_eq,
    ``Wilf.Degrees.Reserve.Machine.patternRank_unrank,
    ``Wilf.Degrees.Reserve.Machine.recoverPattern_eq,
    ``Wilf.Degrees.Reserve.Machine.recoverCell_iff,
    ``Wilf.Degrees.Reserve.Machine.recoverOutside_iff,
    ``Wilf.Degrees.Reserve.Machine.patternStream_eq,
    ``Wilf.Degrees.Reserve.Machine.columnStream_eq,
    ``Wilf.Degrees.Reserve.Machine.outsideBit_eq,
    ``Wilf.Degrees.Reserve.Machine.outsideKeys_eq,
    ``Wilf.Degrees.Reserve.Machine.columnKeys_eq,
    ``Wilf.Degrees.Reserve.Machine.treeRead_time,
    ``Wilf.Degrees.Reserve.Machine.readPrefix_time,
    ``Wilf.Degrees.Reserve.Machine.countPrefix_time,
    ``Wilf.Degrees.Reserve.Machine.packedProduct_time,
    ``Wilf.Degrees.Reserve.Machine.columnProduct_time,
    ``Wilf.Degrees.Reserve.Machine.outsideProduct_time,
    ``Wilf.Insertion.Strip.unpackCount_time,
    ``Wilf.Insertion.Strip.packedBase_time,
    ``Wilf.Degrees.Reserve.Machine.columnFactor_time,
    ``Wilf.Degrees.Reserve.Machine.outsideFactor_time,
    ``Wilf.Degrees.Reserve.Machine.orbitFirst_time,
    ``Wilf.Degrees.Reserve.Machine.unrank_time,
    ``Wilf.Degrees.Reserve.Machine.readPattern_time,
    ``Wilf.Degrees.Reserve.Machine.completeWord_time,
    ``Wilf.Degrees.Reserve.Machine.recoverPattern_time,
    ``Wilf.Degrees.Reserve.Machine.recoverCell_time,
    ``Wilf.Degrees.Reserve.Machine.recoverOutside_time,
    ``Wilf.Degrees.Reserve.Machine.writePattern_time,
    ``Wilf.Degrees.Reserve.Machine.patternStream_time,
    ``Wilf.Degrees.Reserve.Machine.columnStream_time,
    ``Wilf.Degrees.Reserve.Machine.treeCode_time,
    ``Wilf.Degrees.Reserve.Machine.rank_time,
    ``Wilf.Insertion.Strip.Table.patternTree_cut,
    ``Wilf.Insertion.Strip.Table.patternEdge_eq,
    ``Wilf.Insertion.Strip.take_blocks_iff,
    ``Wilf.Degrees.Reserve.Machine.patternWidth_le,
    ``Wilf.Degrees.Reserve.Machine.patternWidth_eq,
    ``Wilf.Insertion.Strip.enough,
    ``Wilf.Insertion.Strip.Table.patternTree_root,
    ``Wilf.Insertion.Strip.Prefix.packed_size,
    ``Wilf.Degrees.Reserve.Machine.prefixCountAt_coefficients,
    ``Wilf.Degrees.Reserve.Machine.treeCode_width,
    ``Wilf.Degrees.Reserve.Machine.patternWidth_time,
    ``Wilf.Degrees.Reserve.Machine.columnFactor_eq,
    ``Wilf.Degrees.Reserve.Machine.outsideFactor_eq,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_copy,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.excess,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.read_iff,
    ``Wilf.Degrees.Reserve.Machine.joinExcess_eq,
    ``Wilf.Degrees.Reserve.Machine.incident_eq,
    ``Wilf.LocalDivision.Unrestricted.delta_eq,
    ``Wilf.LocalDivision.Stage.excess_reverse,
    ``Wilf.LocalDivision.Stage.network_excess,
    ``Wilf.LocalDivision.Network.mul_carry,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_invalid,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.score,
    ``Wilf.Degrees.Reserve.Machine.joinScore_time,
    ``Wilf.Degrees.Reserve.Machine.joinExcess_time,
    ``Wilf.LocalDivision.Unrestricted.delta_poly,
    ``Wilf.Degrees.SignedInput.index_lt,
    ``Wilf.Degrees.Ready.field_budget,
    ``Wilf.Insertion.Strip.Table.node_bounds,
    ``Wilf.LocalDivision.Network.carry_le,
    ``Wilf.Degrees.SignedInput.split_rank,
    ``Wilf.Degrees.SignedInput.pattern_width,
    ``Wilf.Degrees.SignedInput.join_fields,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.address_injective,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.read_address,
    ``Wilf.Degrees.rankRoom_time,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_copy,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.patternScore_copy,
    ``Wilf.Degrees.Reserve.Machine.readsProduct,
    ``Wilf.Insertion.Strip.Table.patternEdge_mean,
    ``Wilf.Insertion.Strip.Prefix.cost_mean,
    ``Wilf.Insertion.Strip.Prefix.scalar_product,
    ``Wilf.Fourier.Grid.degree_test,
    ``Wilf.Degrees.Reserve.Machine.weightedProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedColumns_eq,
    ``Wilf.Degrees.Reserve.Machine.WeightedColumn.value_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedOutside_eq,
    ``Wilf.Degrees.Reserve.Machine.orbitTerm_eq,
    ``Wilf.Degrees.Reserve.Machine.pairCost_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedPoint_eq,
    ``Wilf.Degrees.Reserve.Machine.gridFilter_eq,
    ``Wilf.Degrees.Reserve.Machine.costAverage_eq,
    ``Wilf.Degrees.Reserve.Machine.scalarProject_eq,
    ``Wilf.Degrees.Reserve.Machine.scaledResidue_eq,
    ``Wilf.Degrees.Reserve.Machine.fullGrid_iff,
    ``Wilf.Degrees.Reserve.Machine.checkedPatternScore_time,
    ``Wilf.Degrees.Reserve.Machine.fullGrid_time,
    ``Wilf.Degrees.Reserve.Machine.patternScore_time,
    ``Wilf.Degrees.Reserve.Machine.patternResidue_time,
    ``Wilf.Degrees.Reserve.Machine.costAverage_time,
    ``Wilf.Degrees.Reserve.Machine.weightedProduct_time,
    ``Wilf.Degrees.Reserve.Machine.gridFilter_time,
    ``Wilf.Degrees.Reserve.Machine.weightedColumns_time,
    ``Wilf.Degrees.Reserve.Machine.weightedOutside_time,
    ``Wilf.Degrees.Reserve.Machine.orbitTerm_time,
    ``Wilf.Degrees.Reserve.Machine.cycleProduct_time,
    ``Wilf.Degrees.Reserve.Machine.gridTest_time,
    ``Wilf.Degrees.Reserve.Machine.scalarPoint_time,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.patternScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_copy,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.score,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.excess,
    ``Wilf.Insertion.Strip.Table.gridTree_cut,
    ``Wilf.Insertion.Strip.Table.gridTree_zero,
    ``Wilf.Insertion.Strip.split_prefix,
    ``Wilf.Degrees.Reserve.Machine.gridResidue_eq,
    ``Wilf.Degrees.Reserve.Machine.gridGate_eq,
    ``Wilf.Degrees.Reserve.Machine.gridArrow_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedValue_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedFixed_eq,
    ``Wilf.Degrees.Reserve.Machine.weightedStrip_eq,
    ``Wilf.Insertion.Strip.WeightedRows.count_eq,
    ``Wilf.Degrees.Reserve.Machine.splitScore_eq,
    ``Wilf.Degrees.Reserve.Machine.gridScore_time,
    ``Wilf.Degrees.Reserve.Machine.gridResidue_time,
    ``Wilf.Degrees.Reserve.Machine.gridGate_time,
    ``Wilf.Degrees.Reserve.Machine.gridConsistent_time,
    ``Wilf.Degrees.Reserve.Machine.weightedValue_time,
    ``Wilf.Degrees.Reserve.Machine.weightedFixed_time,
    ``Wilf.Insertion.Strip.WeightedRows.count_time,
    ``Wilf.Insertion.Strip.WeightedRows.state_bound,
    ``Wilf.Degrees.Reserve.Machine.splitScore_time,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.key_of_checks,
    ``Wilf.Degrees.Reserve.Machine.gridConsistent_iff,
    ``Wilf.Insertion.Strip.Table.gridTree_valid_iff,
    ``Wilf.Degrees.Reserve.Machine.gridConsistent_map_iff,
    ``Wilf.Degrees.Reserve.Machine.localScore_eq,
    ``Wilf.Degrees.Reserve.Machine.gridIndices_injective,
    ``Wilf.Degrees.Reserve.Machine.GridSplit.key_injective,
    ``Wilf.Degrees.Reserve.Machine.PatternJoin.key_injective,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_copy,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.score,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.excess,
    ``Wilf.Degrees.Reserve.Machine.splitScore_eq_at,
    ``Wilf.Degrees.Reserve.Machine.rowResidue_eq,
    ``Wilf.Degrees.Reserve.Machine.rowPoint_eq,
    ``Wilf.Degrees.Reserve.Machine.gridOffset_eq,
    ``Wilf.Degrees.Reserve.Machine.gridLength_eq,
    ``Wilf.Degrees.Reserve.Machine.rowCorrection_eq,
    ``Wilf.Degrees.Reserve.Machine.rowProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.rowFilter_eq,
    ``Wilf.Degrees.Reserve.Machine.rowMark_eq,
    ``Wilf.Insertion.Strip.Table.determinantTree_cut,
    ``Wilf.Insertion.Cost.doubleMean_prefix,
    ``Wilf.Insertion.Cost.tag_rowEdge,
    ``Wilf.Insertion.Cost.Tagged.project,
    ``Wilf.Insertion.Cost.doubleMean_term,
    ``Wilf.Fourier.Machine.windowMean_eq,
    ``Wilf.Fourier.Machine.mixedDet_eq,
    ``Wilf.Fourier.Machine.markedFactor_cast,
    ``Wilf.Fourier.Machine.markedCorrection_eq,
    ``Wilf.Fourier.Machine.base_sum,
    ``Wilf.Degrees.Reserve.Machine.rowScore_time,
    ``Wilf.Degrees.Reserve.Machine.rowResidue_time,
    ``Wilf.Degrees.Reserve.Machine.rowPoint_time,
    ``Wilf.Degrees.Reserve.Machine.rowProduct_time,
    ``Wilf.Degrees.Reserve.Machine.rowCorrection_time,
    ``Wilf.Degrees.Reserve.Machine.gridOffset_time,
    ``Wilf.Degrees.Reserve.Machine.gridLength_time,
    ``Wilf.Fourier.Machine.windowMean_time,
    ``Wilf.Fourier.Machine.windowTest_time,
    ``Wilf.Fourier.Machine.mixedDet_time,
    ``Wilf.Fourier.Machine.markedFactor_time,
    ``Wilf.Fourier.Machine.markedCorrection_time,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.key_of_checks,
    ``Wilf.Degrees.Reserve.Machine.rowDigits_iff,
    ``Wilf.Insertion.Strip.Table.determinantTree_valid_iff,
    ``Wilf.Insertion.Strip.Table.cycleTree_cut,
    ``Wilf.Insertion.Cost.doubleMean_cycles,
    ``Wilf.Insertion.Cost.tag_cyclePrefix,
    ``Wilf.Insertion.Cost.tag_joined,
    ``Wilf.Insertion.Cost.weight_dvd,
    ``Wilf.Degrees.Reserve.Machine.RowSplit.key_injective,
    ``Wilf.Insertion.Strip.Table.cycleTree_valid_iff,
    ``Wilf.Insertion.Strip.Table.cycleTree_zero,
    ``Wilf.Degrees.Reserve.Machine.seriesCycleProduct_eq,
    ``Wilf.Degrees.Reserve.Machine.seriesCycleProduct_time,
    ``Wilf.Degrees.Reserve.Machine.cycleTotal_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleTotal_time,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_copy,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.excess,
    ``Wilf.Degrees.Reserve.Machine.reverseScore_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleResidue_eq,
    ``Wilf.Degrees.Reserve.Machine.cyclePoint_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleTerm_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleOffset_eq,
    ``Wilf.Degrees.Reserve.Machine.sideFilter_eq,
    ``Wilf.Degrees.Reserve.Machine.pairAt_eq,
    ``Wilf.Degrees.Reserve.Machine.rowKernel_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleSeries_eq,
    ``Wilf.Degrees.Reserve.Machine.joinedSeries_eq,
    ``Wilf.Degrees.Reserve.Machine.cycleScore_time,
    ``Wilf.Degrees.Reserve.Machine.reverseScore_time,
    ``Wilf.Degrees.Reserve.Machine.cycleResidue_time,
    ``Wilf.Degrees.Reserve.Machine.cyclePoint_time,
    ``Wilf.Degrees.Reserve.Machine.cycleTerm_time,
    ``Wilf.Degrees.Reserve.Machine.cycleOffset_time,
    ``Wilf.Degrees.Reserve.Machine.pairAt_time,
    ``Wilf.Degrees.Reserve.Machine.sideFilter_time,
    ``Wilf.Degrees.Reserve.Machine.rowKernel_time,
    ``Wilf.Degrees.Reserve.Machine.cycleSeries_time,
    ``Wilf.Degrees.Reserve.Machine.joinedSeries_time,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.valid_iff,
    ``Wilf.Degrees.Reserve.Machine.pairConsistent_iff,
    ``Wilf.Degrees.Reserve.Machine.tupleValid_iff,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.score,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_copy,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.excess,
    ``Wilf.Degrees.Reserve.Machine.typeResidue_eq,
    ``Wilf.Insertion.Strip.Table.columnWords_cut,
    ``Wilf.Insertion.Strip.Table.afterCycles_eq,
    ``Wilf.Insertion.Cost.sum_weight,
    ``Wilf.Degrees.Reserve.Machine.degreeSeries_eq,
    ``Wilf.LocalDivision.Unrestricted.Column.evaluate_eq,
    ``Wilf.Degrees.Reserve.Machine.typeScore_time,
    ``Wilf.Degrees.Reserve.Machine.typeResidue_time,
    ``Wilf.Degrees.Reserve.Machine.degreeSeries_time,
    ``Wilf.LocalDivision.Unrestricted.Column.evaluate_poly,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.valid_time,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_invalid,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.valid_iff,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.digits_iff,
    ``Wilf.LocalDivision.Unrestricted.Column.valid_eq,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.score,
    ``Wilf.Degrees.Reserve.Machine.CycleJoin.key_injective,
    ``Wilf.Degrees.Reserve.Machine.TypeJoin.key_injective,
    ``Wilf.Degrees.Reserve.Machine.pairDigit_lt,
    ``Wilf.Degrees.Reserve.Machine.rowTuple_injective,
    ``Wilf.Degrees.Reserve.Machine.pairConsistent_map_iff,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_code,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.rank_bounds,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.patternWidth_bound,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.shortMask_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_valid,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.padded_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.describes,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.codes,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.label_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.grid_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.pattern_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.row_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.cycle_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.type_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.embedding,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.label_injective,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.signed_pack,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.signed_invalid,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.unique,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.packRaw_unique,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.parse_flatten,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.readSmall_eq,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.readRaw_eq,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.flatten_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_label,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_invalid,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.uniform,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.readRaw_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.validRaw_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.smallFields_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.readSmall_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.checkHead_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.checkBlank_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.validRaw_pack,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.checkHead_iff,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.checkBlank_iff,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.smallFields_length,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.smallFields_lt,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.headBits_injective,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.stamp_injective,
    ``Wilf.Insertion.Upper.no_individual_codes,
    ``Wilf.Insertion.Upper.layer_larger,
    ``Wilf.Insertion.Upper.factorial_gap,
    ``Wilf.Insertion.Upper.rounded_lower,
    ``Wilf.Insertion.Upper.entropy_round,
    ``Wilf.Insertion.Upper.entropy_fixed_deriv,
    ``Wilf.Insertion.Lower.binomial,
    ``Wilf.Insertion.Upper.log_upper,
    ``Wilf.Insertion.Upper.floors_le,
    ``Wilf.Degrees.Binomial.fromRank,
    ``Wilf.Insertion.Upper.rounded_upper,
    ``Wilf.Degrees.TableReader.uniform,
    ``Wilf.Degrees.TableReader.describes,
    ``Wilf.Degrees.readLarge_eq, ``Wilf.Degrees.readLarge_mem,
    ``Wilf.Degrees.Bounded.small, ``Wilf.Degrees.Bounded.degree_bound,
    ``Wilf.Degrees.Bounded.recover, ``Wilf.Degrees.Bounded.colored_iff,
    ``Wilf.Degrees.Bounded.encode_bound, ``Wilf.Degrees.Bounded.encode_iff,
    ``Wilf.short_prime_interval, ``Wilf.prime_supply,
    ``Wilf.noIsolates_hard, ``Wilf.first_difference_of_allowed, ``Wilf.degree_counts_of_allowed,
    ``Wilf.mem_SharpP₁_iff_machine, ``Wilf.mem_FP₁_iff_machine, ``Wilf.burnside,
    ``Wilf.card_autPairs, ``Wilf.u_size, ``Wilf.Certificate.valid_iff,
    ``Wilf.Certificate.verify_iff, ``Wilf.Certificate.verify_poly,
    ``Wilf.Certificate.acceptCount_eq, ``Wilf.factorial_mul_u_mem, ``Wilf.graphBatch,
    ``Wilf.u_mem_FP₁, ``Wilf.separation_of_no_algorithm, ``Wilf.burnside_pairOrbits,
    ``Wilf.pairOrbits_cycleType, ``Wilf.classSize_mul, ``Wilf.fibre_sum,
    ``Wilf.Markers.ClassPairs.read_two_bases,
    ``Wilf.Markers.ClassPairs.two_bases_unique,
    ``Wilf.Markers.ClassPairs.read_grid,
    ``Wilf.Markers.ClassPairs.gcd_length,
    ``Wilf.Markers.ClassPairs.gcd_scaled,
    ``Wilf.Markers.ClassPairs.gcd_marker,
    ``Wilf.Markers.ClassPairs.volume_unique,
    ``Wilf.Markers.ClassPairs.marker_injective,
    ``Wilf.Markers.ClassPairs.read_population,
    ``Wilf.Markers.ClassPairs.force_populations,
    ``Wilf.Markers.ClassPairs.read_interaction,
    ``Wilf.Markers.ClassPairs.volume_lt_period,
    ``Wilf.Markers.ClassPairs.class_populations,
    ``Wilf.Markers.ClassPairs.class_totals,
    ``Wilf.Markers.ClassPairs.read_entry,
    ``Wilf.Markers.ClassPairs.scale_poly,
    ``Wilf.Markers.ClassPairs.rowPrime_poly,
    ``Wilf.Markers.ClassPairs.columnPrime_poly,
    ``Wilf.Markers.ClassPairs.classMarker_poly,
    ``Wilf.Markers.ClassPairs.period_poly,
    ``Wilf.Markers.ClassPairs.read_entry_poly,
    ``Wilf.PrimeSearch.interval_spec, ``Wilf.PrimeSearch.force_prime_layers, ``Wilf.PrimeSearch.force_product_layer,
    ``Wilf.PrimeSearch.layerCheck_iff, ``Wilf.PrimeSearch.layerCheck_poly, ``Wilf.PrimeSearch.allParts_nodup,
    ``Wilf.PrimeSearch.correctCell_eq, ``Wilf.PrimeSearch.correctCell_poly, ``Wilf.PrimeSearch.Record.count_eq,
    ``Wilf.Z_hard, ``Wilf.graph_hard, ``Wilf.graph_hard_oracle, ``Wilf.factorial_mul_u_complete,
    ``Wilf.W1_iff, ``Wilf.W1_graph_iff, ``Wilf.wilf_iff, ``Wilf.no_W1_iff, ``Wilf.graph_quotient_iff,
    ``unary_output_bound, ``Batch.toCountingTuring, ``UnaryComplete,
    ``Batch.decodeMany_correct, ``Batch.decodeMany_poly, ``Batch.trans,
    ``Batch.computableInPolyTime, ``Cslib.Complexity.mem_SharpP_iff_exists_machine]
  for name in targets do
    let used ← collectAxioms name
    let extra := used.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError m!"{name} depends on unexpected axioms {extra}"
  logInfo m!"Checked {targets.length} declarations against the three standard Lean axioms."
