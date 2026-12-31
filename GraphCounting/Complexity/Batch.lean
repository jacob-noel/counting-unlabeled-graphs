module

public import GraphCounting.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-!
# Nonadaptive composition

An outer query gives a whole block of inner queries. Concatenate these blocks
without padding or deduplication. Their lengths depend only on the outer input,
so the decoder can restore the blocks even when some are empty.

Lengths count replies. Within a reply, the natural number is encoded in binary.
-/

@[expose] public section

namespace GraphCounting

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace Batch

variable {α β γ : Type} {src : α ↪ List Bool} {mid : β ↪ List Bool} {dst : γ ↪ List Bool}
  {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}

/-- Decode an ordered list of instances using a single list of replies. -/
def decodeMany (r : Batch src mid f g) (p : List α × List ℕ) : List ℕ :=
  let lengths := p.1.map fun a => (r.queries a).length
  let blocks := lengths.splitLengths p.2
  (p.1.zip blocks).map r.decode

/-- The prefix of replies assigned to the first instance has exactly its query length.
After it is removed, the same argument applies to the remaining instances. -/
theorem decodeMany_correct (r : Batch src mid f g) (xs : List α) :
    r.decodeMany (xs, (xs.flatMap r.queries).map g) = xs.map f := by
  unfold decodeMany
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.splitLengths_cons]
    rw [List.take_left' (List.length_map g), List.drop_left' (List.length_map g),
        List.zip_cons_cons, List.map_cons, r.correct, ih]

/-- Splitting uses unary lengths, while all block entries stay in binary.
The time bound holds for arbitrary decoder inputs, including malformed answers. -/
theorem decodeMany_poly (r : Batch src mid f g) :
    ComputableInPolyTime r.decodeMany
      (encProd (encList src) (encList encNat)) (encList encNat) := by
  have instances := fst (encList src) (encList encNat)
  have replies := snd (encList src) (encList encNat)
  have lengths := (map r.queries_poly.length_list').comp instances
  have blocks := splitLengths lengths replies
  have pairs := (zip src (encList encNat)).comp (instances.prod blocks)
  exact (map r.decode_poly).comp pairs

/-- Any two consecutive batch reductions can be replaced by one nonadaptive
batch. The sum of inner widths is a uniform bit bound known before querying. -/
def trans (r : Batch src mid f g) (s : Batch mid dst g h) : Batch src dst f h where
  queries a := (r.queries a).flatMap s.queries
  width a := ((r.queries a).map s.width).sum
  decode p := r.decode (p.1, s.decodeMany (r.queries p.1, p.2))
  queries_poly := by
    simpa only [Function.comp_def, List.flatMap_def] using
      (flatten dst).comp ((map s.queries_poly).comp r.queries_poly)
  width_poly := unary_sum.comp ((map s.width_poly).comp r.queries_poly)
  decode_poly := by
    have input := fst src (encList encNat)
    have replies := snd src (encList encNat)
    have inner := s.decodeMany_poly.comp ((r.queries_poly.comp input).prod replies)
    exact r.decode_poly.comp (input.prod inner)
  size := by
    intro a c hc
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
    exact (s.size b c hc).trans (List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))
  correct := by
    intro a
    rw [s.decodeMany_correct, r.correct]

/-- A target in `SharpP` supplies its own width certificate. One extra bit
handles the possibility of exactly `2 ^ p(n)` accepting paths. -/
theorem exists_with_queries (hg : g ∈ SharpP mid)
    {ask : α → List β} {read : α × List ℕ → ℕ}
    (hask : ComputableInPolyTime ask src (encList mid))
    (hread : ComputableInPolyTime read (encProd src (encList encNat)) encNat)
    (correct : ∀ a, read (a, (ask a).map g) = f a) :
    ∃ r : Batch src mid f g, r.queries = ask := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hg
  let bits (b : β) := p.eval (mid b).length + 1
  have hbits : ComputableInPolyTime bits mid encUnary := by
    have code : ComputableInPolyTime mid mid encBits := of_eq (fun _ => rfl)
    have degree := (unary_eval p).comp (length_bits.comp code)
    exact unary_add.comp (degree.prod (const 1))
  refine ⟨⟨ask, fun a => ((ask a).map bits).sum, read, hask,
    unary_sum.comp ((map hbits).comp hask), hread, ?_, correct⟩, rfl⟩
  intro a b hb
  have bound : (g b).size ≤ bits b := by
    simpa only [Nat.size_pow] using Nat.size_le_size (hp b)
  exact bound.trans (List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))

/-- Package polynomial-time queries and decoding with the derived width. -/
theorem ofSharpP (hg : g ∈ SharpP mid)
    {ask : α → List β} {read : α × List ℕ → ℕ}
    (hask : ComputableInPolyTime ask src (encList mid))
    (hread : ComputableInPolyTime read (encProd src (encList encNat)) encNat)
    (correct : ∀ a, read (a, (ask a).map g) = f a) :
    Nonempty (Batch src mid f g) := by
  obtain ⟨r, _⟩ := exists_with_queries hg hask hread correct
  exact ⟨r⟩

/-- A parsimonious reduction to a counting problem needs just one answer. -/
theorem ofParsimonious (hg : g ∈ SharpP mid) (red : ParsimoniousReducible src mid f g) :
    Nonempty (Batch src mid f g) := by
  obtain ⟨q, hq, eq⟩ := red
  apply ofSharpP hg (ask := fun a => [q a]) (read := fun p => p.2.headD 0)
  · exact (cons mid).comp (hq.prod (const []))
  · exact listHeadDWithInput (snd src (encList encNat)) (const 0)
  · exact fun a => (eq a).symm

theorem refl (hf : f ∈ SharpP src) : Nonempty (Batch src src f f) :=
  ofParsimonious hf (ParsimoniousReducible.refl src f)

/-- Replace an efficient oracle by its algorithm, computing all its answers
in the same order as the query list. -/
theorem computableInPolyTime (r : Batch src mid f g)
    (hg : ComputableInPolyTime g mid encNat) : ComputableInPolyTime f src encNat := by
  have answers := (map hg).comp r.queries_poly
  have run := r.decode_poly.comp (id'.prod answers)
  exact run.of_enc_eq fun a => congrArg encNat (r.correct a).symm

end Batch

/-- Hardness propagates along batches. Membership of the new target is a
separate obligation. -/
theorem UnaryComplete.transfer {g h : ℕ → ℕ} (hg : UnaryComplete g)
    (r : Batch encUnary encUnary g h) (hh : h ∈ SharpP₁) : UnaryComplete h := by
  refine ⟨hh, fun f hf => ?_⟩
  obtain ⟨s⟩ := hg.2 f hf
  exact ⟨s.trans r⟩

end GraphCounting
