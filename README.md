# Counting unlabeled graphs is #P₁-complete

Jacob Noel

[Paper](paper/counting-unlabeled-graphs.pdf) · [XeLaTeX source](paper/counting-unlabeled-graphs.tex) · [Specification](Specification.lean) · [Proof guide](#guide-to-the-proofs)

Let $u_n$ count isomorphism classes of simple graphs on $n$ vertices. The paper proves that
this sequence is $\#\mathrm{P}_1$-complete under polynomial-time nonadaptive reductions.
Each query specifies only the number of vertices. A second theorem gives a single
polynomial-time witness verifier for counts with any prescribed set of allowed degrees.

Appendix B of the paper maps each numbered result to its Lean declarations.
[Solution.lean](Solution.lean) contains the statements of Theorem 1.1 and Corollary 1.2.
[DegreeTheorems.lean](experiments/lee/DegreeTheorems.lean) covers Theorem 1.3 and
Corollaries 1.4 and 1.5.

## Checking the certificate

The [manifest](LEAN-SHA256SUMS) lists the Lean sources, build instructions, and dependency pins.
Its SHA-256 digest is printed at the end of Appendix B. From the repository root, check the
digest and the files it covers with

~~~sh
shasum -a 256 LEAN-SHA256SUMS
shasum -a 256 -c LEAN-SHA256SUMS
~~~

For the full check, install Git, Make, Python 3.9 or later, and Elan.
The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and its libraries.
The bounded-degree proof also uses [Troy Lee’s graph algorithms](experiments/lee/README.md).
The commands below assume a checkout of that project in a sibling directory.

~~~sh
git clone https://github.com/troyjlee/graph-iso-lean.git ../graph-iso-lean
make cache
make check-all GRAPH_ISO=../graph-iso-lean
~~~

The combined check runs `make check` and then builds the degree proofs. The
[degree checker](experiments/lee/check.py) reads the pinned revision from Git and
applies the compatibility edits in temporary files. [Audit.lean](Audit.lean) and
[AuditPlacement.lean](experiments/lee/AuditPlacement.lean) check statements and axiom
dependencies. [ProofRoutes.lean](ProofRoutes.lean) and the degree audit trace the
constructions used in the proofs.

### Independent comparison

[Challenge.lean](Challenge.lean) contains five statements for Theorem 1.1 and
Corollary 1.2. Its five `sorry` markers are placeholders for the comparator.
The solution and the audits are independent of this file. For a comparison, keep the
specification, challenge, [configuration](comparator.json), toolchain, and dependency pins
fixed. The challenge and solution both import the same specification.

To run this optional check, use a separate clean Linux checkout with Elan and bubblewrap
installed, before any build has created a `.lake` directory. As an unprivileged user, run

~~~sh
lake comparator --paranoid
~~~

The [manual GitHub Actions workflow](.github/workflows/comparator.yml) runs the same command.

## Guide to the proofs

The five conclusions in `Solution.lean` cover Theorem 1.1 and Corollary 1.2.
[DegreeTheorems.lean](experiments/lee/DegreeTheorems.lean) combines the
bounded-radius and signed verifiers for Theorem 1.3 and its corollaries.
Run the [second check](experiments/lee/README.md) for these three results.
The following map uses names relative to `GraphCounting.Wilf`. The [specification](Specification.lean) fixes the
graph quotient and the meaning of polynomial bit time. The [batch
definition](GraphCounting/Complexity/Batch.lean) specifies a list of unary
queries and a decoder.

| Statement | Proof and scope |
| --- | --- |
| Theorem 1.1 | [u_complete](GraphCounting/Wilf/Membership.lean) combines `u_mem` and [graph_hard](GraphCounting/Wilf/Theorem.lean). |
| Corollary 1.2 | [wilf_iff, no_W1_iff](GraphCounting/Wilf/Theorem.lean) use hardness and `factorial_mul_u_mem`, via automorphism pairs and exact division. The same file proves `factorial_mul_u_complete`. |
| Theorem 1.3 | `allowed_degrees` proves `R ∈ SharpP encBits` for the raw indicator vector. [AuditPlacement](experiments/lee/AuditPlacement.lean) expands the quotient count and the common witness polynomial. |
| Corollary 1.4 | `degree_counts` gives membership for both unary pairs and their single unary index, using [degree_counts_of_allowed](GraphCounting/Wilf/DegreeCorollaries.lean). |
| Corollary 1.5 | `first_difference` includes the initial value, the difference identity, and unary completeness. [noIsolates_hard](GraphCounting/Wilf/DegreeCorollaries.lean) supplies the nonadaptive reduction. |

### Hardness

| Statement | Main declarations |
| --- | --- |
| Lemma 2.1 | `Capped.packed_eq`, `Capped.carry_room`, `Capped.tail_lt_one`, `Capped.interpolate_eq` and `Capped.decodeLayer_eq`. [layersBatch_interval and layersBatch_values](GraphCounting/Wilf/CappedTables.lean) recover all losses from the same $2J+1$ samples, each queried by a single unary pair code. |
| Lemma 2.2 | [Padding.residual_loss and residual_cross_loss](GraphCounting/Wilf/ResidualLoss.lean) allow singleton parts and empty slots, with all copies restored. [Appendix.score_loss](GraphCounting/Wilf/AppendixResidual.lean) applies both estimates to the derangement tables. |
| Proposition 3.1 | `Capped.cast_count`, `Capped.decodeCap_eq`, [Capped.decodeCap_poly](GraphCounting/Wilf/CappedSample.lean) and `Capped.graph_bits`. [capsBatch_interval and capsBatch_values](GraphCounting/Wilf/CappedTables.lean) recover the entire triangle of caps at once. |
| Lemma 4.1 | `Markers.ClassPairs.read_two_bases` and `two_bases_unique`. |
| Lemma 4.2 | `Markers.ClassPairs.read_grid`, `force_populations`, `read_interaction`, `read_entry_poly` and [Query.cell_batch](GraphCounting/Wilf/QueryShifts.lean). [ClassTable.full_table and mass](GraphCounting/Wilf/ClassTable.lean) give one nonadaptive batch for every cell in the box and the rational normalization in (4.1). |
| Lemma 5.1 | `PrimeSearch.force_prime_layers`, `force_product_layer`, `correctCell_eq`, `correctCell_poly` and [Query.full_incidence_table](GraphCounting/Wilf/IncidenceBatch.lean) recover the entire box including its zero entries. |
| Theorem 6.1 | `Sweep.simulation`, `Diagonal.compile`, `Diagonal.valid_count` and [HeadWindow.incidence_counts](GraphCounting/Wilf/HeadPresentation.lean). [Query.hard_of_incidence](GraphCounting/Wilf/DiagonalBatch.lean) and the graph reduction use the same list decoder and factorial division. [Query.hard_of_full_tables](GraphCounting/Wilf/IncidenceHardness.lean) also charges the cost of finding an entry when the sequence supplies the entire table. |
| §7 | [Query.diagonal_batch](GraphCounting/Wilf/DiagonalBatch.lean) bounds the actual batch in `graph_hard`. The interval contains $2J+1$ orders starting at $256(J+1)^2$. The input-length exponent is $8976\xi r^2$ with the machine and alphabet fixed. |
| Appendix A | [derangement_tables_complete, derangement_unary_complete](GraphCounting/Wilf/Theorem.lean) use `Appendix.positive_D` and `Appendix.positive_Z`. |

### Membership

| Statement | Main declarations |
| --- | --- |
| Lemma 8.1 | [Network.local_division_int](GraphCounting/Wilf/LocalDivision.lean) proves (8.2) for an integer quotient. The verifier uses its counting form through `count_positions`. |
| Lemma 8.2 | `LocalDivision.Reader.witnesses` and `Reader.Codes.count_eq` give the signed counting construction. The unrestricted application uses `LocalDivision.Unrestricted.identity_room` and `budget_bound`. |
| Lemma 9.1 | [Insertion.cycle_insertion](GraphCounting/Wilf/Insertion.lean) and `Insertion.symbol_product`. |
| Proposition 9.2 | [Insertion.fixed_graph_determinant](GraphCounting/Wilf/InsertionGraphs.lean) and `Fourier.determinant_fixed`. |
| Lemma 10.1 | `Coloring.selected_sum_zero` proves vanishing for arbitrary selected degrees. [selectedMask, selectedPrefix_eq and selectedPrefix_time](GraphCounting/Wilf/ColoringPrefix.lean) compute each prefix using the grid expression in (10.2), for any subset of $\{0,\ldots,D\}$. |
| §10 verifier | `Fourier.graph_positions`, `LocalDivision.Determinant.compute_poly`, `Fourier.Machine.uniform` and `Fourier.Machine.count` lead to [u_mem](GraphCounting/Wilf/Membership.lean). |

### Degree restrictions

The length of the input mask is the
number of vertices. [DegreeNormalize](GraphCounting/Wilf/DegreeNormalize.lean)
handles complementation and the last degree for the parity test.
For bounded radius, [DegreeBounded](GraphCounting/Wilf/DegreeBounded.lean)
proves the smaller-side bound, the reversible change of adjacency and
the degree bound $3k$. [DegreeLeaves](GraphCounting/Wilf/DegreeLeaves.lean)
removes the colors, with degree at most $3k+3$. The [separate §11.1
check](experiments/lee/README.md) proves both correctness and polynomial
bit time for the bounded-radius verifier. [Placement.simpleForm_poly](experiments/lee/BoardTime.lean)
canonizes the matrix of a graph of bounded degree. [Machine.recover_eq](experiments/lee/RepresentativeTime.lean)
identifies the decoded matrix with the chosen representative.
[Bounded.restricted_mem](experiments/lee/BoundedTime.lean) counts exactly
$R(\mathrm{bits})$ on masks within any fixed radius and zero outside it,
using $n^2$ witness bits. [FixedDegree](experiments/lee/FixedDegree.lean)
specializes this to regularity and maximum degree for fixed $k$.

| Statement | Scope |
| --- | --- |
| §11.2 | [Strip.DP.count_eq](GraphCounting/Wilf/DegreeRowTable.lean) and [state_bound](GraphCounting/Wilf/DegreeRowTableTime.lean) give the integer recurrence and its storage bound. [patternValue_eq](GraphCounting/Wilf/DegreeWeightValue.lean) evaluates any realization with the two-sided recurrence. [inputWeight_spec and inputWeight_time](GraphCounting/Wilf/DegreeWeight.lean) compute the integer input of Table 11.1 in polynomial bit time. |
| §11.3 | `Insertion.Cost` proves the cost substitution and column identities. [Insertion.Strip.Table.positions](GraphCounting/Wilf/DegreeNetwork.lean) uses the five steps of Table 11.1. [patternTree_cut](GraphCounting/Wilf/DegreePatternEdge.lean) proves the weighted product formula at a cut of a pattern word. |
| Lemma 11.1 | [pattern_count](GraphCounting/Wilf/InsertionStripEntropy.lean) and [Table.copy_bits](GraphCounting/Wilf/DegreeCopies.lean) bound the number of patterns and copies. [SignedInput.split_rank, join_fields and index_lt](GraphCounting/Wilf/DegreeCopyFields.lean) bound the fields. [CopyCode.short_code](GraphCounting/Wilf/DegreeShortReader.lean) gives the injection, length, exact image test and sign for every mask of positive radius. [CopyCode.padded_fits](GraphCounting/Wilf/DegreeSignedReader.lean) uses these bounds in the final verifier. |
| Lemma 12.1 | [writeFloor_eq, readFloor_eq and their time bounds](GraphCounting/Wilf/DegreeReserveView.lean) implement [Reserve.injection and inverse](GraphCounting/Wilf/DegreeReserveInjection.lean) on every floor position. [reservation_codes](GraphCounting/Wilf/DegreePositionWrite.lean) proves the word-level image test and recovery for the same injection. |
| Proposition 12.2 | [Insertion.Upper.proposition_12_2, log_positions, error_zero](GraphCounting/Wilf/InsertionUpperLimit.lean) give the finite upper bounds and vanishing error. [Degrees.large_window](GraphCounting/Wilf/DegreeWindow.lean) combines them with the lower estimate and the injection. |

At and above the explicit cutoff, [DegreePrepare](GraphCounting/Wilf/DegreePrepare.lean)
computes the radius, chooses the complement if needed and applies the
parity test. The resulting triple fixes the network and the parameters
of the reservation. [DegreeCopyWidth](GraphCounting/Wilf/DegreeCopyWidth.lean)
computes the reserved word length $b$ from the middle degree profile.
`Ready.capacity` proves that the network has at most $2^b$ signed copies
and at least $2^b$ positions.

[Bounded.allowed_of_descriptions](experiments/lee/BoundedTime.lean)
combines the two branches using the verifier from
[§8.2](GraphCounting/Wilf/LocalDivisionVerifier.lean).
The [position code](GraphCounting/Wilf/DegreePosition.lean) uses
$n\,\mathrm{size}(n)+n+2n^2$ bits. The [type and side fields](GraphCounting/Wilf/DegreeTypeHeader.lean)
recover the [standard permutation](GraphCounting/Wilf/DegreeCyclePerm.lean)
of §9 and test that the side is constant on each cycle. The next two
fields give the full adjacency matrix with each singleton in row zero
and the binary floor index. The verifier checks the range of the index
using the integer input weight. During [reverse reflection](GraphCounting/Wilf/DegreeReflectionCheck.lean)
it checks that each required negative level is reached. It recovers the
original $b$-bit word at a reserved position.

[TableReader](GraphCounting/Wilf/DegreeTableReader.lean) uses the
[integer weight](GraphCounting/Wilf/DegreeWeight.lean) directly. Each
cycle contributes its length at its last label, which determines the
class size. After testing invariance and cost, the reader checks that
every star uses row zero. It subtracts the observed singleton marks
from each row before applying the recurrence, then checks the degrees
outside the rows.

[countPrefix_eq](GraphCounting/Wilf/DegreePrefixCount.lean) and
[countPrefix_time](GraphCounting/Wilf/DegreePrefixCountTime.lean) compute
the number of retained completions of any numeric prefix in polynomial
bit time. Each star counts once. The [integer product](GraphCounting/Wilf/DegreePackedCount.lean)
stores the coefficient of each cost in a separate block of bits.
[readPattern_iff](GraphCounting/Wilf/DegreePatternRestore.lean) checks
the full rank and recovers the standard matrix during the grid split.
[treeRead_iff](GraphCounting/Wilf/DegreeTreeCode.lean) checks the depth
and first rank during the pattern join. At depth zero it also accepts
the empty root in the absence of retained patterns.

### Signed copies in Table 11.1

[CopyCode.uniform and CopyCode.describes](GraphCounting/Wilf/DegreeSignedReader.lean)
supply the polynomial-time calculation and its coding proof to
`TableReader`. The [binary reader](GraphCounting/Wilf/DegreeBinaryFields.lean)
uses three stage bits, the type and side header, a rank, and
[fixed-width digits](GraphCounting/Wilf/DegreeSmallFields.lean) for the
index and two lists. The [dispatch proof](GraphCounting/Wilf/DegreeDispatch.lean)
reads every copy at its sign. The [converse](GraphCounting/Wilf/DegreeDispatchImage.lean)
and `signed_invalid` reject extra descriptions, including nonzero padding.

| Stage | Calculation and sign proof |
| --- | --- |
| Split the cycle grid | [gridResidue_eq](GraphCounting/Wilf/DegreeGridReader.lean) restores the pattern and applies the weighted strip recurrence with the remaining degree tests. [GridSplit.gridScore_copy](GraphCounting/Wilf/DegreeGridCopies.lean) uses the difference of the incident residues. |
| Join patterns | [readsProduct](GraphCounting/Wilf/DegreePatternReader.lean) computes the entire weighted product at a cut by grid orthogonality. [PatternJoin.checkedPatternScore_copy](GraphCounting/Wilf/DegreePatternGrid.lean) checks the complete grid. |
| Split determinant rows | [rowResidue_eq](GraphCounting/Wilf/DegreeRowReader.lean) uses the mixed determinant, correction and degree filters. [RowSplit.rowScore_copy](GraphCounting/Wilf/DegreeRowCopies.lean) includes the last choice of a row. |
| Join cycles | [cycleResidue_eq](GraphCounting/Wilf/DegreeCycleReader.lean) multiplies the factors for fixed pairs and selected degrees. [CycleJoin.cycleScore_copy](GraphCounting/Wilf/DegreeCycleCopies.lean) uses the reversed tree. |
| Join types | [typeResidue_eq](GraphCounting/Wilf/DegreeTypeReader.lean) applies the column recurrence after setting the cost marker to one. [TypeJoin.typeScore_copy](GraphCounting/Wilf/DegreeTypeCopies.lean) checks the multiplicity prefix. |

For the Laurent substitution in (11.3), the implementation evaluates
the positive and negative powers on two copies of the same grid.
[Cost.Tagged](GraphCounting/Wilf/DegreeDoubleGrid.lean) records the
factor $z^{p+q}$ for a pair of indices $p,q$. Thus both indices are
below the grid order whenever the term survives truncation. The
[window calculation](GraphCounting/Wilf/DegreeDoubleMean.lean) keeps
$0\le\eta+p-q\le nk$ on the full product. The two identities
`doubleMean_prefix` and [doubleMean_cycles](GraphCounting/Wilf/DegreeDoubleGridCycles.lean)
identify this computation with the Laurent coefficient sum at every cut.

The formal verifier uses the absolute cutoff in the proof of Theorem 1.3.
[InsertionLowerTest](GraphCounting/Wilf/InsertionLowerTest.lean) proves
the integer comparison in the subsequent remark and its time bound.
For the comparison after Proposition 12.2, [rounded_lower and rounded_upper](GraphCounting/Wilf/InsertionRoundedEntropy.lean)
bound the entropy loss when the edge count is rounded down.
[no_individual_codes](GraphCounting/Wilf/InsertionIndividualCodes.lean)
proves that for all sufficiently large $k$, even the graphs with exactly
$\lfloor nk/2\rfloor$ edges cannot be injected into the floor positions.
Three unnumbered arguments remain outside the checked statements.
They concern the E versus NE consequence in the introduction, the
$O(\log^2 \ell)$ query-size observation in §1.2, and the optional
search-based choice of verifier in §12.3.
