# Allowed degrees and the bounded-radius verifier

[BoundedTime](BoundedTime.lean) proves
`GraphCounting.Wilf.Degrees.Bounded.restricted_mem`. For every fixed
$k$, the following function of the raw input mask belongs to #P.
Here $n$ is the length of the mask and $S$ is its set of allowed degrees.

$$
R_k(S) = \begin{cases}
R(S) & \text{if }\min(d,n-1-d)\le k\text{ for every }d\in S,\\
0 & \text{otherwise.}
\end{cases}
$$

The verifier guesses exactly $n^2$ bits. [BoundedWitness](BoundedWitness.lean)
proves the bijection with admissible isomorphism classes, and
`test_eq` identifies the polynomial-time test with that predicate on
each such word. [FixedDegree](FixedDegree.lean) specializes the result
to regular graphs and graphs of maximum degree at most $k$ for fixed
$k$, with the order supplied in unary.

[DegreeTheorems](DegreeTheorems.lean) proves `allowed_degrees`,
`degree_counts` and `first_difference` for Theorem 1.3 and Corollaries
1.4 and 1.5. [DegreeSolution](DegreeSolution.lean) proves the public
statements from these results and imports the five original declarations
from [Solution](../../Solution.lean). The [comparator](../../comparator.json)
checks all eight together. The joining theorem `allowed_of_large` uses CSLib's
conditional closure to select between the two algorithms at the
absolute cutoff in [InsertionLowerTest](../../GraphCounting/Wilf/InsertionLowerTest.lean).
For the large-radius branch, [CopyCode](../../GraphCounting/Wilf/DegreeSignedReader.lean)
provides both inputs to `allowed_of_descriptions`. The proof uses
[TableReader](../../GraphCounting/Wilf/DegreeTableReader.lean) to combine
the signed-copy calculation with the position code, floor injection,
image test and word recovery.

## Reproducing the check

Run from the root of the Lean project with Python 3.9 or later and
a local checkout of [Troy Lee's graph-iso-lean](https://github.com/troyjlee/graph-iso-lean)
containing the pinned commit.

~~~sh
python3 -B experiments/lee/check.py ../graph-iso-lean
~~~

[check.py](check.py) uses [prepare.py](prepare.py) to read the sources at
`70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a` directly from Git, leaving
the checkout unchanged. It stages the 149 upstream source files in
`.prepared/GraphIso`. The `GraphIso` and `Placement` libraries in
[lakefile.toml](../../lakefile.toml) use this project's Lean 4.37.0
and mathlib pins. The [independent comparison](../../README.md#independent-comparison)
uses the same sources and targets in a fresh checkout.
The roots are `GraphIso.Solver.LuksBounded`, `GraphIso.Solver.ValenceBounded`,
`GraphIso.Coherent.ListProg` and `GraphIso.TM.Main`. Lee's source
targets 4.35.0-rc2.
The upstream code is under the [Apache 2.0 license](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/LICENSE).

The Placement library builds every local Lean module with Lean warnings as errors.
[AuditPlacement](AuditPlacement.lean) checks axiom dependencies against
`propext`, `Classical.choice` and `Quot.sound`. It follows the counting
and machine proofs from the final declarations. The type checks count classes on the
[public quotient](../../Specification.lean) by testing their graph
representatives directly. They expand the common witness polynomial
in Theorem 1.3, check both encodings in Corollary 1.4, and use the
public nonadaptive reduction and the additive identity in Corollary 1.5.

### Compatibility edits for Lean 4.37

[lean437.json](lean437.json) lists each one-based line number, the complete
original line and its replacement. [prepare.py](prepare.py) checks the
module list and edit counts, requires exactly one match at the specified
position and verifies the SHA-256 of each edited file. It reads the pinned
Git blobs with replacement objects disabled.

| Module | Lines changed | Change |
| --- | ---: | --- |
| `Groups/PCore` | 5 | Qualify the derived series and its lemmas with `Subgroup`. |
| `Groups/LinearPGroup` | 5 | Use factorial multiplicity on lines 56–58 and 76. Let Lean infer the normality instance on line 378. |
| `Graph/Twins` | 8 | Use `supportFinset` and its emptiness and membership lemmas for permutations. |
| `Groups/Coprime` | 11 | Qualify `Group.Abelianization` in the proof, preserving the import. |

In `card_le_two_pow_of_isPGroup_perm`, mathlib's `Nat.padicValNat_def`
identifies the two valuations. The two edited lemma applications use
`multiplicity_dvd_iff_le` and `Nat.Prime.sub_one_mul_multiplicity_factorial`
with the same nonzero factorial and prime hypotheses.

## From a string to a labeling coset

Let $G$ act on an invariant window $W$. The selector starts with one
word $x$. It returns a translate $c$ such that the restriction of $c$
to $W$ depends only on the orbit of the restriction of $x$.
In Lee's string-isomorphism convention the request puts $c$ first and
$x$ second. Its answer is
$$
\{g\in G : c(v)=x(gv)\text{ for }v\in W\}=t\operatorname{Aut}_{G,W}(c).
$$
Thus the returned stabilizer is already in the coordinates of the
chosen word.

* [Decompose](Decompose.lean) sorts the orbit partition. On a transitive
  window of size greater than one it uses a maximal block system and
  the kernel of the action on blocks. [BlockChoice](BlockChoice.lean)
  proves independence from the generating list.
* [Selection](Selection.lean) visits the parts in order, carrying the
  last word and stabilizer. For each coset representative it processes
  all blocks, then compares the resulting words on the current window.
  [SelectionPass](SelectionPass.lean) proves that different valid
  transporters leave corresponding words in the same stabilizer orbit.
* [WindowSelector](WindowSelector.lean) proves `select_realizes`,
  `select_iff` and `label_coset`. The first gives a single group element
  on the entire domain. The second compares restrictions even with
  different generating lists and window orders. The third identifies
  the complete coset realizing the chosen restriction.

## From a root edge to a graph

1. [EdgeLevels](EdgeLevels.lean) and [LevelOrder](LevelOrder.lean)
   put the distance levels in a common order. The two endpoints of the
   chosen edge occupy positions 0 and 1. Their transposition generates
   the first prefix group by [RootGenerators](RootGenerators.lean).
2. [CanonicalAction](CanonicalAction.lean) applies the selector to the
   induced action on subsets of the current level. The entries record
   horizontal edges and counts of children by parent set.
   [StageOrder](StageOrder.lean) orders the children by the transported
   parent sets. Equal panels then give identical edges through the next
   prefix, independently of ties within each class.
3. [StageLift](StageLift.lean) proves that the selected word's stabilizer,
   restricted to old vertices, is precisely the subgroup that extends
   in the new labeling. Lifting its generators and adding permutations
   within twin classes gives the next group. [RootedLayers](RootedLayers.lean)
   iterates this construction for $n$ steps, including the final horizontal
   edges. [RootedForm](RootedForm.lean) proves invariance under isomorphisms
   of unordered rooted edges.
4. [ConnectedForm](ConnectedForm.lean) takes the least sorted adjacency
   table over root edges. [ComponentForm](ComponentForm.lean) orders the
   connected forms, preserving multiplicities. [GraphForm](GraphForm.lean)
   proves `graph_sound` and `graph_eq_iff` for this executable graph
   algorithm and transfers them to mathlib's simple graphs.
5. [BoundedForm](BoundedForm.lean) applies the result at degree $3k+3$ to
   the [leaf encoding](../../GraphCounting/Wilf/DegreeLeaves.lean).
   [DecodeLeaves](DecodeLeaves.lean) reads nonleaves in increasing order,
   recovers the colors from the degree drops and inverts the adjacency
   change. In [BoundedWitness](BoundedWitness.lean), `project_bijective`
   identifies accepted matrices with the admissible quotient classes.
   Comparing the entire matrix also rejects loops and asymmetric witnesses.

## Cost of the computation

[CallBound](CallBound.lean) charges visits, all branches, and internal
transporter calls. At section bound $b$ and window length $m$,
`select_calls` gives at most $6$ units for $m=0$ and
$12m^{c+1}-6$ otherwise, where $c=3b^3+3b^2+12b+1$.
[SelectProg](SelectProg.lean) implements the recursion and string solver
as one tagged procedure. Its proof charges sorting, decomposition, word
comparisons, transport and generator operations. [LabelMachine](LabelMachine.lean)
adds preprocessing and the last coset request. The original generator
list may have arbitrary length. [WordBound](WordBound.lean) proves equality
of serialized word lengths under the chosen permutation.

[SingleRoot](SingleRoot.lean) proves the section bound
$b=\max(2,(\Delta-1)!)$ for every prefix group of a graph rooted at one
edge. [LayerProgram](LayerProgram.lean) charges construction of the
subset domain, induced generators and attachment word from the graph,
level vector, current stage and generators. `Placement.Layer.layer_poly`
uses [BitTime](BitTime.lean), Lee's compiler and CSLib's
`TM2.run_polyTime` to obtain one polynomial-time machine on the serialized
inputs for each fixed degree bound. The encoding on both sides is
`encList (encFinite Sym)`.

[LayerCosts](LayerCosts.lean) follows the actual sequence of rooted
states. `uniform_calls` gives a common polynomial trace bound in the
graph order for each of three operations at every stage. These are
labeling the attachment word, applying the placement permutation to
the graph, and lifting the generators. The bound uses the proved size
limit on the list passed from the preceding stage.

[AdvanceProg](AdvanceProg.lean) constructs the placement from the
ordered children and iterates the rooted step. Its loop invariant
identifies both the graph and the generators after each round.
[CandidateProg](CandidateProg.lean) pays for computing distances and
sorting the vertices anew for each oriented edge. [ConnectedProg](ConnectedProg.lean)
minimizes over at most $\Delta n$ choices, treating orders zero and one
separately. [GraphProg](GraphProg.lean) uses the partition of the
vertices to bound the total size of the components during assembly.

## From bits to the verifier

* `Placement.graph_poly` gives polynomial bit time on serialized adjacency
  lists. [BoardProg](BoardProg.lean) encloses the same graph program
  between conversions to and from the adjacency matrices used by the
  verifier. [BoardTime](BoardTime.lean) proves `simpleForm_poly` with
  CSLib's nested Boolean-list encoding. Each square matrix of order $m$
  uses exactly $m(2m+2)+1$ symbols in the intermediate representation.
* [LeafBoard](LeafBoard.lean) labels the roots and their private leaves
  by positions in an explicit list. [RepresentativeTime](RepresentativeTime.lean)
  proves equality with the mathematical representative using invariance
  under renumbering. [UnleafBoard](UnleafBoard.lean) recovers the old
  vertices in increasing order and [MaskBoard](MaskBoard.lean) reverses
  the complement mask.
* [MaskRadius](MaskRadius.lean) checks the cutoff directly on the input.
  [WitnessBoard](WitnessBoard.lean) reads the matrix, checks the degrees,
  and converts the decoded matrix back to the original bit order.
  The degree check supplies the bound required by the canonizer on every
  input where the comparison can affect acceptance.
