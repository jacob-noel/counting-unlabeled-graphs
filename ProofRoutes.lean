import Solution
import GraphCounting
import Lean.Util.CollectAxioms

/-! # Proof routes in the certificate

This check uses the private bodies from the compiled project. It follows
constants occurring in values, including proof terms, and deliberately
ignores occurrences in declaration types and import lists.
-/

open Lean GraphCounting

private def traceProject (env : Environment) (name : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [name]
  repeat
    let c :: rest := stack | break
    stack := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.checked.get.find? c | continue
    let some body := info.value? (allowOpaque := true) | continue
    for k in body.getUsedConstants do
      if [`GraphCounting, `UnlabelledGraphs, `_private.GraphCounting, `_private.Solution].any
          (·.isPrefixOf k) then
        stack := k :: stack
  return seen

private def requireRoute (root : Name) (required : List Name) : Lean.Elab.Command.CommandElabM Unit := do
  let seen := traceProject (← getEnv) root
  for dep in required do
    unless seen.contains dep do
      throwError m!"{root} no longer uses {dep}"
  logInfo m!"{root} reaches {required.length} required declarations."

run_cmd do
  requireRoute ``UnlabelledGraphs.hardness
    [``Wilf.prime_supply, ``Wilf.short_prime_interval, ``Wilf.Padding.residual_loss,
     ``Batch.rows, ``BatchList.sum, ``Wilf.Query.sumRows, ``Wilf.Query.divideFactorial,
     ``Wilf.Capped.carry_room, ``Wilf.graph_hard, ``Wilf.Query.diagonal_batch, ``Wilf.HeadWindow.incidence_counts, ``Wilf.Diagonal.valid_count,
     ``Wilf.Sweep.simulation, ``Wilf.Query.graph_batch, ``Wilf.Capped.decodeCap_eq,
     ``Wilf.Capped.tail_lt_one, ``Wilf.Capped.interpolate_eq, ``Wilf.LagrangeRows.read_falling,
     ``Wilf.Markers.ClassPairs.read_two_bases, ``Wilf.Markers.ClassPairs.read_grid]
  requireRoute ``Wilf.Capped.layersBatch_values
    [``Wilf.Capped.layersBatch, ``Wilf.Capped.cast_layerCount, ``Wilf.Capped.requests_eq,
     ``Wilf.Capped.decodeLayer_poly, ``Wilf.Capped.count_size, ``Wilf.UnaryPair.pack_poly]
  requireRoute ``Wilf.Capped.capsBatch_values
    [``Wilf.Capped.capsBatch, ``Wilf.Capped.cast_count, ``Wilf.Capped.capAnswers_eq,
     ``Wilf.Capped.capAnswers_poly, ``Wilf.Capped.decodeCap_eq, ``Wilf.Capped.decodeCap_poly]
  requireRoute ``Wilf.Markers.ClassTable.full_table
    [``Wilf.Markers.ClassTable.support, ``Wilf.Markers.ClassTable.denominator_time,
     ``Wilf.Query.cell_batch, ``Wilf.Markers.ClassPairs.read_grid,
     ``Wilf.IncidenceList.enumerateBox, ``Batch.rows]
  requireRoute ``Wilf.Markers.ClassTable.mass [``Wilf.Markers.tuple_mass]
  requireRoute ``Wilf.Query.full_incidence_table
    [``Wilf.Query.table_assignments, ``Wilf.Query.unary_table_batch,
     ``Wilf.IncidenceList.enumerate, ``Wilf.Query.quantity_le, ``Batch.rows]
  requireRoute ``Wilf.Query.capped_recovers_tables [``Wilf.Query.full_incidence_table]
  requireRoute ``Wilf.Query.hard_of_full_tables
    [``Wilf.Query.RecoversIncidenceTables.entries, ``Wilf.Query.hard_of_incidence]
  requireRoute ``Wilf.Query.hard_of_incidence
    [``Wilf.HeadWindow.incidence_counts, ``Wilf.Diagonal.valid_count,
     ``Wilf.Query.sumRows, ``Wilf.Query.divideFactorial, ``Batch.rows, ``BatchList.sum]
  requireRoute ``UnlabelledGraphs.completeness
    [``UnlabelledGraphs.hardness, ``UnlabelledGraphs.membership]
  -- The proof in §1 uses automorphism pairs and exact division independently
  -- of the signed membership verifier in §§8–10.
  requireRoute ``UnlabelledGraphs.wilf
    [``Wilf.graph_hard, ``Wilf.factorial_mul_u_mem, ``Wilf.Certificate.acceptCount_eq,
     ``Wilf.card_autPairs, ``Wilf.factorialDecode_correct, ``Wilf.factorialDecode_poly]
  if (traceProject (← getEnv) ``UnlabelledGraphs.wilf).contains ``Wilf.u_mem then
    throwError "The equivalence uses the unrestricted membership proof."
  requireRoute ``UnlabelledGraphs.conjecture [``Wilf.wilf_iff]
  requireRoute ``Wilf.first_difference_of_allowed
    [``Wilf.noIsolates_zero, ``Wilf.u_zero, ``Wilf.u_succ,
     ``Wilf.noIsolates_of_allowed, ``Wilf.noIsolates_hard]
  requireRoute ``Wilf.u_succ [``Wilf.IsolatedVertex.card_with_isolate]
  requireRoute ``Wilf.noIsolates_eq [``Wilf.u_succ]
  requireRoute ``Wilf.noIsolates_hard
    [``Wilf.graph_hard, ``Wilf.positiveBatch, ``Wilf.u_eq_sum]
  requireRoute ``Wilf.derangement_unary_complete [``Wilf.derangement_tables_complete]
  requireRoute ``Wilf.Z_hard
    [``Wilf.Appendix.positive_Z, ``Wilf.Appendix.score_bound, ``Wilf.Appendix.score_loss,
     ``Wilf.Padding.residual_cross_loss, ``Wilf.Padding.residual_cross_bound, ``Wilf.Padding.G_pad]
  requireRoute ``Wilf.derangement_tables_complete
    [``Wilf.Appendix.positive_Z, ``Wilf.Appendix.positive_D, ``Wilf.Diagonal.valid_count]
  requireRoute ``Wilf.LocalDivision.Network.count_positions
    [``Wilf.LocalDivision.Network.local_division_int, ``Wilf.LocalDivision.Network.mul_carry,
     ``Wilf.LocalDivision.Network.sum_excess]
  requireRoute ``Wilf.Fourier.graph_positions
    [``Wilf.Insertion.cycle_insertion, ``Wilf.Insertion.symbol_product, ``Wilf.Fourier.symbol_mean,
     ``Wilf.Coloring.sum_zero, ``Wilf.Coloring.series_palette, ``Wilf.LocalDivision.Network.local_division]
  requireRoute ``Wilf.Insertion.Cost.columns_zero
    [``Wilf.Coloring.selected_sum_zero, ``Wilf.Insertion.Cost.join_cycle, ``Wilf.Coloring.filter_palette, ``Wilf.Coloring.sum_zero]
  requireRoute ``UnlabelledGraphs.membership
    [``Wilf.LocalDivision.Determinant.compute_eq, ``Wilf.LocalDivision.Determinant.compute_poly,
     ``Wilf.Fourier.Machine.uniform, ``Wilf.FiniteGraphs.least_spec,
     ``Wilf.FiniteGraphs.compareClass_iff, ``Wilf.FiniteGraphs.compareClass_time, ``Wilf.LocalDivision.Network.local_division,
     ``Wilf.LocalDivision.Reader.Codes.count_eq, ``Wilf.LocalDivision.Unrestricted.identity_room,
     ``Wilf.Insertion.cycle_insertion, ``Wilf.Insertion.fixed_graph_determinant,
     ``Wilf.Coloring.sum_zero, ``Wilf.Fourier.symbol_mean,
     ``Wilf.LocalDivision.Types.U_step, ``Wilf.Fourier.Machine.realizes,
     ``Wilf.Fourier.Machine.efficient, ``Wilf.Fourier.Machine.residue_eq]
  requireRoute ``Wilf.Insertion.Strip.Table.positions
    [``Wilf.Insertion.Strip.input_sum, ``Wilf.Insertion.Strip.split_input,
     ``Wilf.Insertion.Strip.empty_eq, ``Wilf.Insertion.Strip.edge_sum,
     ``Wilf.Insertion.Strip.cycle_sum, ``Wilf.Insertion.Cost.columns_zero,
     ``Wilf.LocalDivision.Network.local_division]
  requireRoute ``Wilf.Degrees.large_window
    [``Wilf.Insertion.Strip.Table.copy_bits, ``Wilf.Insertion.Strip.pattern_count,
     ``Wilf.Insertion.Lower.Middle.floor_lower, ``Wilf.Degrees.Reserve.layout,
     ``Wilf.Degrees.readBits_eq, ``Wilf.Degrees.Binomial.round_trip,
     ``Wilf.Degrees.Reserve.inverse_injection, ``Wilf.Degrees.Layout.Params.read_store,
     ``Wilf.Degrees.Reserve.unrank_eq, ``Wilf.Degrees.Reflection.recover_forward]
  requireRoute ``Wilf.Degrees.mask_window
    [``Wilf.Degrees.large_window, ``Wilf.Degrees.normalize, ``Wilf.Degrees.last_degree,
     ``Wilf.Fourier.Machine.grid_spec, ``Wilf.Insertion.Upper.log_positions]
  requireRoute ``Wilf.Degrees.Ready.capacity
    [``Wilf.Degrees.Ready.window_with_width, ``Wilf.Degrees.large_window_with_width,
     ``Wilf.Degrees.copyWidth_eq, ``Wilf.Degrees.readBits_eq, ``Wilf.Insertion.Strip.Table.copy_bits]
  requireRoute ``Wilf.Degrees.reservedWidth_time
    [``Wilf.Degrees.copyWidth_time, ``Wilf.Degrees.Reserve.rows_poly,
     ``Wilf.Degrees.Reserve.blockSize_poly, ``Wilf.Degrees.Layout.Machine.profile_time,
     ``Wilf.Insertion.Lower.width_poly]
  requireRoute ``Wilf.Degrees.readLarge_eq
    [``Wilf.Degrees.prepare_spec, ``Wilf.Degrees.orient_spec, ``Wilf.Degrees.count_reflect,
     ``Wilf.Degrees.lastChoice_spec, ``Wilf.Degrees.parity_zero, ``Wilf.Degrees.Ready.window,
     ``Wilf.Degrees.large_window_with_width, ``Wilf.LocalDivision.Reader.Codes.count_eq]
  requireRoute ``Wilf.Degrees.readLarge_mem
    [``Wilf.Degrees.prepare_time, ``Wilf.Degrees.radius_time, ``Wilf.Degrees.orient_time,
     ``Wilf.Degrees.lastChoice_time, ``Wilf.Degrees.impossible_time,
     ``Wilf.LocalDivision.Reader.Uniform.verify_poly]
  requireRoute ``Wilf.Degrees.TableReader.describes
    [``Wilf.Degrees.Ready.reservation,
     ``Wilf.Degrees.Reserve.Machine.writeWord_eq,
     ``Wilf.Degrees.Reserve.Machine.readWord_eq,
     ``Wilf.Degrees.Reserve.Machine.extract_eq,
     ``Wilf.Degrees.Reserve.Machine.wordBits_eq,
     ``Wilf.Degrees.Reserve.Machine.writeFloor_eq,
     ``Wilf.Degrees.Reserve.Machine.readFloor_eq,
     ``Wilf.Degrees.Reserve.Machine.exists_identityFloor,
     ``Wilf.Degrees.Reserve.Machine.unpack_eq,
     ``Wilf.Degrees.Reserve.Machine.readCandidate_eq,
     ``Wilf.Degrees.Reserve.Machine.agrees_iff,
     ``Wilf.Degrees.Reserve.Machine.candidate_eq,
     ``Wilf.Degrees.Reserve.Machine.readMiddle_eq,
     ``Wilf.Degrees.Reserve.Machine.paint_eq,
     ``Wilf.Degrees.Reserve.Machine.samePattern_iff,
     ``Wilf.Degrees.Reserve.Machine.boardRank_eq,
     ``Wilf.Degrees.Reserve.Machine.boardUnrank_eq,
     ``Wilf.Degrees.Reserve.Machine.boardCount_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.unpack_eq
    [``Wilf.Degrees.Reserve.Machine.Catalog.counts,
     ``Wilf.Degrees.Reserve.Machine.scanStrip_describes,
     ``Wilf.Degrees.Reserve.Machine.scan_eq,
     ``Wilf.Degrees.Reserve.Machine.marked_eq,
     ``Wilf.Degrees.Reserve.Machine.positions_indexed,
     ``Wilf.Degrees.Reserve.Machine.Counts.rank_eq,
     ``Wilf.Degrees.Reserve.Machine.Counts.unrank_eq,
     ``Wilf.Degrees.Reserve.step_eq,
     ``Wilf.Insertion.Strip.DP.count_eq,
     ``Wilf.Insertion.Strip.rowTable_eq,
     ``Wilf.Degrees.Reflection.Machine.restore_eq,
     ``Wilf.Degrees.Reflection.Machine.checkedRestore_snd,
     ``Wilf.Degrees.Reflection.Machine.visits_forward,
     ``Wilf.Degrees.Reflection.visit_inverse]
  requireRoute ``Wilf.Degrees.TableReader.uniform
    [``Wilf.Degrees.Reserve.Machine.readWord_time,
     ``Wilf.Degrees.Reserve.Machine.unpackWord_time,
     ``Wilf.Degrees.Reserve.Machine.extract_time,
     ``Wilf.Degrees.Reserve.Machine.unpack_time,
     ``Wilf.Degrees.Reserve.Machine.pack_time,
     ``Wilf.Degrees.Reserve.Machine.samePattern_time,
     ``Wilf.Degrees.Reserve.Machine.paint_time,
     ``Wilf.Degrees.Reserve.Machine.degreeCode_time,
     ``Wilf.Degrees.Reserve.Machine.degreeWord_time,
     ``Wilf.Degrees.Reserve.Machine.boardRank_time,
     ``Wilf.Degrees.Reserve.Machine.boardUnrank_time,
     ``Wilf.Degrees.Reserve.Machine.boardCount_time,
     ``Wilf.Degrees.Reserve.Machine.wordBits_time,
     ``Wilf.Insertion.Strip.DP.state_bound,
     ``Wilf.Degrees.Reflection.Machine.send_time,
     ``Wilf.Degrees.Reflection.Machine.checkedRestore_time,
     ``Wilf.Degrees.Reflection.Machine.hit_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.writeWord_time
    [``Wilf.Degrees.Reserve.Machine.packWord_time,
     ``Wilf.Degrees.Reserve.Machine.present_time,
     ``Wilf.Degrees.Binomial.makeGraph_time,
     ``Wilf.Degrees.Reserve.Machine.scanData_time,
     ``Wilf.Insertion.Strip.DP.count_time]
  requireRoute ``Wilf.Insertion.Strip.Table.type_rep
    [``Wilf.Consecutive.type_perm,
     ``Wilf.Consecutive.lengths_type,
     ``Wilf.Consecutive.cycles]
  requireRoute ``Wilf.Degrees.TableReader.describes
    [``Wilf.Degrees.Reserve.Machine.reservation_codes,
     ``Wilf.Degrees.Reserve.Machine.positionValid_iff,
     ``Wilf.Degrees.Reserve.Machine.position_bound,
     ``Wilf.Degrees.Reserve.Machine.positionData_inj,
     ``Wilf.Degrees.Reserve.Machine.positionWord_data,
     ``Wilf.Degrees.Reserve.Machine.validHeader_iff,
     ``Wilf.Degrees.Reserve.Machine.sidesValid_iff,
     ``Wilf.Degrees.Reserve.Machine.images_rep,
     ``Wilf.Degrees.Reserve.Machine.identityBits_eq,
     ``Wilf.Consecutive.perm_val,
     ``Wilf.Insertion.Upper.floors_le]
  requireRoute ``Wilf.Degrees.TableReader.uniform
    [``Wilf.Degrees.Reserve.Machine.positionValid_time,
     ``Wilf.Degrees.Reserve.Machine.readPosition_time,
     ``Wilf.Degrees.Reserve.Machine.within_time,
     ``Wilf.Degrees.Reserve.Machine.positionHeader_time,
     ``Wilf.Degrees.Reserve.Machine.validHeader_time,
     ``Wilf.Degrees.Reserve.Machine.sidesValid_time,
     ``Wilf.Degrees.Reserve.Machine.matrixField_time,
     ``Wilf.Degrees.Reserve.Machine.indexField_time,
     ``Wilf.Consecutive.nextLabel_time]
  requireRoute ``Wilf.Degrees.TableReader.describes
    [``Wilf.Degrees.Reserve.Machine.inputWeight_spec,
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
     ``Wilf.Insertion.Strip.DP.count_eq]
  requireRoute ``Wilf.Degrees.TableReader.uniform
    [``Wilf.Degrees.Reserve.Machine.inputWeight_time,
     ``Wilf.Degrees.Reserve.Machine.graphOK_time,
     ``Wilf.Degrees.Reserve.Machine.typeMass_time,
     ``Wilf.Degrees.Reserve.Machine.firstRows_time,
     ``Wilf.Degrees.Reserve.Machine.patternValue_time,
     ``Wilf.Degrees.Reserve.Machine.rowBlocks_time,
     ``Wilf.Degrees.Reserve.Machine.isColumn_time,
     ``Wilf.Degrees.Reserve.Machine.count_time,
     ``Wilf.Insertion.Strip.DP.count_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.writePosition_time
    [``Wilf.Degrees.Reserve.Machine.identityBits_time,
     ``Wilf.Degrees.Reserve.Machine.writeWord_time,
     ``Wilf.Degrees.Reserve.Machine.wordBits_time,
     ``Wilf.Degrees.Reserve.Machine.pack_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.treeRead_iff
    [``Wilf.Degrees.Reserve.Machine.patternTree_valid_iff,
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
     ``Wilf.Degrees.Reserve.Machine.word_parts_iff]
  requireRoute ``Wilf.Degrees.Reserve.Machine.readPattern_iff
    [``Wilf.Degrees.Reserve.Machine.writePattern_eq,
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
     ``Wilf.Degrees.Reserve.Machine.columnKeys_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.treeRead_time
    [``Wilf.Degrees.Reserve.Machine.readPrefix_time,
     ``Wilf.Degrees.Reserve.Machine.countPrefix_time,
     ``Wilf.Degrees.Reserve.Machine.packedProduct_time,
     ``Wilf.Degrees.Reserve.Machine.columnProduct_time,
     ``Wilf.Degrees.Reserve.Machine.outsideProduct_time,
     ``Wilf.Insertion.Strip.unpackCount_time,
     ``Wilf.Insertion.Strip.packedBase_time,
     ``Wilf.Degrees.Reserve.Machine.columnFactor_time,
     ``Wilf.Degrees.Reserve.Machine.outsideFactor_time,
     ``Wilf.Degrees.Reserve.Machine.orbitFirst_time,
     ``Wilf.Degrees.Reserve.Machine.unrank_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.readPattern_time
    [``Wilf.Degrees.Reserve.Machine.completeWord_time,
     ``Wilf.Degrees.Reserve.Machine.recoverPattern_time,
     ``Wilf.Degrees.Reserve.Machine.recoverCell_time,
     ``Wilf.Degrees.Reserve.Machine.recoverOutside_time,
     ``Wilf.Degrees.Reserve.Machine.countPrefix_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.writePattern_time
    [``Wilf.Degrees.Reserve.Machine.patternStream_time,
     ``Wilf.Degrees.Reserve.Machine.columnStream_time,
     ``Wilf.Degrees.Reserve.Machine.treeCode_time,
     ``Wilf.Degrees.Reserve.Machine.countPrefix_time,
     ``Wilf.Degrees.Reserve.Machine.rank_time]
  requireRoute ``Wilf.Insertion.Strip.Table.patternTree_cut
    [``Wilf.Insertion.Strip.Table.patternEdge_eq,
     ``Wilf.Insertion.Strip.Prefix.join,
     ``Wilf.Insertion.Strip.wordCut_iff,
     ``Wilf.Insertion.Strip.headPrefix_iff,
     ``Wilf.Insertion.Strip.take_blocks_iff]
  requireRoute ``Wilf.Degrees.Reserve.Machine.patternWidth_le
    [``Wilf.Degrees.Reserve.Machine.patternWidth_eq,
     ``Wilf.Insertion.Strip.enough,
     ``Wilf.Insertion.Strip.pattern_count,
     ``Wilf.Degrees.Reserve.Machine.countPrefix_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_copy
    [``Wilf.Degrees.Reserve.Machine.PatternJoin.excess,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.read_iff,
     ``Wilf.Degrees.Reserve.Machine.treeRead_iff,
     ``Wilf.Degrees.Reserve.Machine.joinExcess_eq,
     ``Wilf.Degrees.Reserve.Machine.incident_eq,
     ``Wilf.Insertion.Strip.Table.patternTree_cut,
     ``Wilf.Insertion.Strip.Prefix.join,
     ``Wilf.LocalDivision.Unrestricted.delta_eq,
     ``Wilf.LocalDivision.Stage.excess_reverse,
     ``Wilf.LocalDivision.Stage.network_excess,
     ``Wilf.LocalDivision.Network.mul_carry]
  requireRoute ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_invalid
    [``Wilf.Degrees.Reserve.Machine.PatternJoin.score,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.read_iff,
     ``Wilf.Degrees.Reserve.Machine.treeRead_iff,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.excess]
  requireRoute ``Wilf.Degrees.Reserve.Machine.joinScore_time
    [``Wilf.Degrees.Reserve.Machine.joinExcess_time,
     ``Wilf.LocalDivision.Unrestricted.delta_poly,
     ``Wilf.Degrees.Reserve.Machine.treeRead_time,
     ``Wilf.Degrees.Reserve.Machine.countPrefix_time]
  requireRoute ``Wilf.Degrees.SignedInput.index_lt
    [``Wilf.Degrees.SignedInput.enough_rank,
     ``Wilf.Insertion.Strip.Table.node_bounds,
     ``Wilf.LocalDivision.Network.carry_le,
     ``Wilf.Degrees.rankLimit_le_iff]
  requireRoute ``Wilf.Degrees.SignedInput.split_rank
    [``Wilf.Degrees.Reserve.Machine.writePattern_eq,
     ``Wilf.Degrees.SignedInput.pattern_width,
     ``Wilf.Degrees.Reserve.Machine.patternWidth_le,
     ``Wilf.Degrees.SignedInput.enough_rank]
  requireRoute ``Wilf.Degrees.SignedInput.join_fields
    [``Wilf.Degrees.Reserve.Machine.treeCode_width,
     ``Wilf.Degrees.SignedInput.pattern_width,
     ``Wilf.Degrees.Reserve.Machine.patternWidth_le,
     ``Wilf.Degrees.SignedInput.enough_rank]
  requireRoute ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_copy
    [``Wilf.Degrees.Reserve.Machine.PatternJoin.patternScore_copy,
     ``Wilf.Degrees.Reserve.Machine.readsProduct,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_copy,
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
     ``Wilf.Degrees.Reserve.Machine.fullGrid_iff]
  requireRoute ``Wilf.Degrees.Reserve.Machine.checkedPatternScore_time
    [``Wilf.Degrees.Reserve.Machine.fullGrid_time,
     ``Wilf.Degrees.Reserve.Machine.patternScore_time,
     ``Wilf.Degrees.Reserve.Machine.joinScore_time,
     ``Wilf.Degrees.Reserve.Machine.patternResidue_time,
     ``Wilf.Degrees.Reserve.Machine.costAverage_time,
     ``Wilf.Degrees.Reserve.Machine.weightedProduct_time,
     ``Wilf.Degrees.Reserve.Machine.gridFilter_time,
     ``Wilf.Degrees.Reserve.Machine.weightedColumns_time,
     ``Wilf.Degrees.Reserve.Machine.weightedOutside_time,
     ``Wilf.Degrees.Reserve.Machine.orbitTerm_time,
     ``Wilf.Degrees.Reserve.Machine.cycleProduct_time,
     ``Wilf.Degrees.Reserve.Machine.gridTest_time,
     ``Wilf.Degrees.Reserve.Machine.scalarPoint_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_invalid
    [``Wilf.Degrees.Reserve.Machine.PatternJoin.patternScore_invalid,
     ``Wilf.Degrees.Reserve.Machine.readsProduct,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.score_invalid,
     ``Wilf.Degrees.Reserve.Machine.fullGrid_iff]
  requireRoute ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_copy
    [``Wilf.Degrees.Reserve.Machine.GridSplit.score,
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
     ``Wilf.Degrees.Reserve.Machine.readPattern_rank,
     ``Wilf.LocalDivision.Stage.network_excess,
     ``Wilf.LocalDivision.Network.mul_carry,
     ``Wilf.Degrees.Reserve.Machine.splitScore_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.gridScore_time
    [``Wilf.Degrees.Reserve.Machine.readPattern_time,
     ``Wilf.Degrees.Reserve.Machine.gridResidue_time,
     ``Wilf.Degrees.Reserve.Machine.gridGate_time,
     ``Wilf.Degrees.Reserve.Machine.gridConsistent_time,
     ``Wilf.Degrees.Reserve.Machine.weightedValue_time,
     ``Wilf.Degrees.Reserve.Machine.weightedFixed_time,
     ``Wilf.Insertion.Strip.WeightedRows.count_time,
     ``Wilf.Insertion.Strip.WeightedRows.state_bound,
     ``Wilf.Degrees.Reserve.Machine.splitScore_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_invalid
    [``Wilf.Degrees.Reserve.Machine.GridSplit.key_of_checks,
     ``Wilf.Degrees.Reserve.Machine.gridConsistent_iff,
     ``Wilf.Insertion.Strip.Table.gridTree_valid_iff,
     ``Wilf.Degrees.Reserve.Machine.gridConsistent_map_iff,
     ``Wilf.Degrees.Reserve.Machine.readPattern_iff,
     ``Wilf.Degrees.Reserve.Machine.localScore_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_copy
    [``Wilf.Degrees.Reserve.Machine.RowSplit.score,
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
     ``Wilf.Insertion.marked_prefix,
     ``Wilf.Fourier.Machine.windowMean_eq,
     ``Wilf.Fourier.Machine.mixedDet_eq,
     ``Wilf.Fourier.Machine.markedFactor_cast,
     ``Wilf.Fourier.Machine.markedCorrection_eq,
     ``Wilf.LocalDivision.Determinant.compute_eq,
     ``Wilf.Fourier.Machine.base_sum,
     ``Wilf.Degrees.Reserve.Machine.scaledResidue_eq]
  requireRoute ``Wilf.Degrees.Reserve.Machine.rowScore_time
    [``Wilf.Degrees.Reserve.Machine.splitScore_time,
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
     ``Wilf.LocalDivision.Determinant.compute_poly]
  requireRoute ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_invalid
    [``Wilf.Degrees.Reserve.Machine.RowSplit.key_of_checks,
     ``Wilf.Degrees.Reserve.Machine.rowDigits_iff,
     ``Wilf.Degrees.Reserve.Machine.fullGrid_iff,
     ``Wilf.Insertion.Strip.Table.determinantTree_valid_iff,
     ``Wilf.Degrees.Reserve.Machine.RowSplit.score]
  requireRoute ``Wilf.Insertion.Strip.Table.cycleTree_cut
    [``Wilf.Insertion.Cost.doubleMean_cycles,
     ``Wilf.Insertion.Cost.tag_cyclePrefix,
     ``Wilf.Insertion.Cost.tag_joined,
     ``Wilf.Insertion.Cost.join_cycle,
     ``Wilf.Insertion.Cost.Tagged.project,
     ``Wilf.Insertion.Cost.weight_dvd]
  requireRoute ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_copy
    [``Wilf.Degrees.Reserve.Machine.CycleJoin.excess,
     ``Wilf.Degrees.Reserve.Machine.reverseScore_eq,
     ``Wilf.Degrees.Reserve.Machine.cycleResidue_eq,
     ``Wilf.Degrees.Reserve.Machine.cyclePoint_eq,
     ``Wilf.Degrees.Reserve.Machine.cycleTerm_eq,
     ``Wilf.Degrees.Reserve.Machine.cycleOffset_eq,
     ``Wilf.Degrees.Reserve.Machine.sideFilter_eq,
     ``Wilf.Degrees.Reserve.Machine.pairAt_eq,
     ``Wilf.Degrees.Reserve.Machine.rowKernel_eq,
     ``Wilf.Insertion.Strip.Table.cycleTree_cut,
     ``Wilf.Insertion.Strip.Table.cycleTree_zero,
     ``Wilf.Insertion.Cost.doubleMean_cycles,
     ``Wilf.Degrees.Reserve.Machine.cycleSeries_eq,
     ``Wilf.Degrees.Reserve.Machine.joinedSeries_eq,
     ``Wilf.Fourier.Machine.windowMean_eq,
     ``Wilf.LocalDivision.Stage.excess_reverse]
  requireRoute ``Wilf.Degrees.Reserve.Machine.cycleScore_time
    [``Wilf.Degrees.Reserve.Machine.reverseScore_time,
     ``Wilf.Degrees.Reserve.Machine.cycleResidue_time,
     ``Wilf.Degrees.Reserve.Machine.cyclePoint_time,
     ``Wilf.Degrees.Reserve.Machine.cycleTerm_time,
     ``Wilf.Degrees.Reserve.Machine.cycleOffset_time,
     ``Wilf.Degrees.Reserve.Machine.pairAt_time,
     ``Wilf.Degrees.Reserve.Machine.sideFilter_time,
     ``Wilf.Degrees.Reserve.Machine.rowKernel_time,
     ``Wilf.Degrees.Reserve.Machine.cycleSeries_time,
     ``Wilf.Degrees.Reserve.Machine.joinedSeries_time,
     ``Wilf.Fourier.Machine.windowMean_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_invalid
    [``Wilf.Degrees.Reserve.Machine.CycleJoin.valid_iff,
     ``Wilf.Degrees.Reserve.Machine.pairConsistent_iff,
     ``Wilf.Degrees.Reserve.Machine.tupleValid_iff,
     ``Wilf.Insertion.Strip.Table.cycleTree_valid_iff,
     ``Wilf.Degrees.Reserve.Machine.CycleJoin.score]
  requireRoute ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_copy
    [``Wilf.Degrees.Reserve.Machine.TypeJoin.excess,
     ``Wilf.Degrees.Reserve.Machine.reverseScore_eq,
     ``Wilf.Degrees.Reserve.Machine.typeResidue_eq,
     ``Wilf.Insertion.Strip.Table.columnWords_cut,
     ``Wilf.Insertion.Strip.Table.afterCycles_eq,
     ``Wilf.Insertion.Cost.cutoff_product,
     ``Wilf.Insertion.Cost.sum_weight,
     ``Wilf.Degrees.Reserve.Machine.joinedSeries_eq,
     ``Wilf.Degrees.Reserve.Machine.selectedSeries_eq,
     ``Wilf.Degrees.Reserve.Machine.selectedPrefix_eq,
     ``Wilf.Degrees.Reserve.Machine.degreeSeries_eq,
     ``Wilf.LocalDivision.Unrestricted.Column.evaluate_prefix,
     ``Wilf.LocalDivision.Stage.excess_reverse]
  requireRoute ``Wilf.Degrees.Reserve.Machine.typeScore_time
    [``Wilf.Degrees.Reserve.Machine.reverseScore_time,
     ``Wilf.Degrees.Reserve.Machine.typeResidue_time,
     ``Wilf.Degrees.Reserve.Machine.rowKernel_time,
     ``Wilf.Degrees.Reserve.Machine.joinedSeries_time,
     ``Wilf.Degrees.Reserve.Machine.selectedSeries_time,
     ``Wilf.Degrees.Reserve.Machine.selectedPrefix_time,
     ``Wilf.Degrees.Reserve.Machine.degreeSeries_time,
     ``Wilf.LocalDivision.Unrestricted.Column.evaluate_poly,
     ``Wilf.Degrees.Reserve.Machine.TypeJoin.valid_time]
  requireRoute ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_invalid
    [``Wilf.Degrees.Reserve.Machine.TypeJoin.valid_iff,
     ``Wilf.Degrees.Reserve.Machine.TypeJoin.digits_iff,
     ``Wilf.Degrees.Reserve.Machine.tupleValid_iff,
     ``Wilf.LocalDivision.Unrestricted.Column.valid_eq,
     ``Wilf.Degrees.Reserve.Machine.TypeJoin.score]
  requireRoute ``Wilf.Degrees.Reserve.Machine.CopyCode.short_code [
    ``Wilf.Degrees.SignedInput.of_mask,
    ``Wilf.Insertion.Strip.pattern_count,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.shortMask_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.rankBits_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.signedAt_time,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_valid,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_sign,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_bound,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.short_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.rank_bounds,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.patternWidth_bound,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.label_fits,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_invalid,
    ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_label]
  requireRoute ``Wilf.Degrees.Reserve.Machine.CopyCode.describes
    [``Wilf.Degrees.Reserve.Machine.CopyCode.codes,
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
     ``Wilf.Degrees.Ready.field_budget,
     ``Wilf.Degrees.Layout.Params.grid_fits,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.padded_fits,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.short_fits,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.rank_bounds,
     ``Wilf.Degrees.SignedInput.index_lt,
     ``Wilf.Degrees.SignedInput.split_rank,
     ``Wilf.Degrees.SignedInput.join_fields,
     ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_copy,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_copy,
     ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_copy,
     ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_copy,
     ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_copy,
     ``Wilf.Degrees.Reserve.Machine.GridSplit.gridScore_invalid,
     ``Wilf.Degrees.Reserve.Machine.PatternJoin.checkedPatternScore_invalid,
     ``Wilf.Degrees.Reserve.Machine.RowSplit.rowScore_invalid,
     ``Wilf.Degrees.Reserve.Machine.CycleJoin.cycleScore_invalid,
     ``Wilf.Degrees.Reserve.Machine.TypeJoin.typeScore_invalid]
  requireRoute ``Wilf.Degrees.Reserve.Machine.CopyCode.uniform
    [``Wilf.Degrees.Reserve.Machine.CopyCode.readRaw_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.validRaw_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.smallFields_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.readSmall_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.dispatch_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.checkHead_time,
     ``Wilf.Degrees.Reserve.Machine.CopyCode.checkBlank_time,
     ``Wilf.Degrees.rankRoom_time,
     ``Wilf.Degrees.Reserve.Machine.gridScore_time,
     ``Wilf.Degrees.Reserve.Machine.checkedPatternScore_time,
     ``Wilf.Degrees.Reserve.Machine.rowScore_time,
     ``Wilf.Degrees.Reserve.Machine.cycleScore_time,
     ``Wilf.Degrees.Reserve.Machine.typeScore_time]
  requireRoute ``Wilf.Insertion.Upper.no_individual_codes
    [``Wilf.Insertion.Upper.layer_larger,
     ``Wilf.Insertion.Upper.factorial_gap,
     ``Wilf.Insertion.Upper.rounded_lower,
     ``Wilf.Insertion.Upper.entropy_round,
     ``Wilf.Insertion.Upper.entropy_fixed_deriv,
     ``Wilf.Insertion.Lower.binomial,
     ``Wilf.Insertion.Upper.log_upper,
     ``Wilf.Insertion.Upper.floors_le,
     ``Wilf.Degrees.Binomial.fromRank]
  requireRoute ``Wilf.Degrees.Bounded.encode_iff
    [``Wilf.Degrees.Bounded.colored_iff, ``Wilf.Degrees.Bounded.restrict,
     ``Wilf.Degrees.Bounded.extend]
