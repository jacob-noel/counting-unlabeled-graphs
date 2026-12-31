module

public import GraphCounting.Wilf.CappedBatch
public import GraphCounting.Wilf.UnaryTuple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # One interval of graph orders for an entire capped reduction

Take the largest requested order before asking any graph questions. The
decoder uses Proposition 3.1 separately at the requested caps, sharing the
same list of graph replies even across different lengths and offsets.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Turing.MultiTapeTM ComputableInPolyTime

/-- The identity permutation fixes every labelled graph. -/
theorem graph_bits (n : ℕ) : (u n).size ≤ n.choose 2 + 1 := by
  have h : u n ≤ 2 ^ n.choose 2 := by
    let e : Equiv.Perm (Fin n) := 1
    calc
      u n ≤ Nat.card (SimpleGraph (Fin n)) :=
        Nat.card_le_card_of_surjective (Quotient.mk (graphIso n)) Quotient.mk_surjective
      _ ≤ Nat.card {G : SimpleGraph (Fin n) // Fixes e G} :=
        Nat.card_le_card_of_injective (fun G => ⟨G, fun _ _ => Iff.rfl⟩)
          (fun _ _ h => congrArg Subtype.val h)
      _ = _ := by
        rw [card_fixed, pairOrbits_cycleType]
        simp [e, E, G, H, orderedSum]
  simpa only [Nat.size_pow] using Nat.size_le_size h

/-- Choose the first maximum, defaulting to zero on the empty list. -/
def greatest (l : List ℕ) : ℕ :=
  (l.filter fun a => l.all fun b => decide (b ≤ a)).getD 0 0

theorem greatest_spec {l : List ℕ} (hl : l ≠ []) :
    greatest l ∈ l ∧ ∀ i ∈ l, i ≤ greatest l := by
  let candidates := l.filter fun a => l.all fun b => decide (b ≤ a)
  have mem (a : ℕ) : a ∈ candidates ↔ a ∈ l ∧ ∀ i ∈ l, i ≤ a := by
    simp [candidates, List.all_eq_true]
  have witness := (mem _).mpr ⟨l.max_mem hl, (List.max_le_iff hl).mp le_rfl⟩
  apply (mem _).mp
  change candidates.getD 0 0 ∈ candidates
  rw [List.getD_eq_getElem _ _ (List.length_pos_of_mem witness)]
  exact List.getElem_mem _

theorem greatest_poly {X : Type} {src : X ↪ List Bool} {l : X → List ℕ}
    (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => greatest (l x)) src encUnary := by
  unfold greatest
  apply listGetDWithInput _ (const 0) 0
  apply filterWithInput hl
  apply allWithInput (hl.comp (fst src encUnary))
  have a := (snd src encUnary).comp (fst (encProd src encUnary) encUnary)
  exact unary_le.comp ((snd (encProd src encUnary) encUnary).prod a)

def cutoff (l : List (ℕ × ℕ)) := greatest (1 :: l.map Prod.fst)

theorem cutoff_pos (l : List (ℕ × ℕ)) : 1 ≤ cutoff l :=
  (greatest_spec (List.cons_ne_nil 1 (l.map Prod.fst))).2 _ List.mem_cons_self

theorem le_cutoff {l : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ l) : p.1 ≤ cutoff l :=
  (greatest_spec (List.cons_ne_nil 1 (l.map Prod.fst))).2 _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hp))

theorem cutoff_le {l : List (ℕ × ℕ)} {b : ℕ} (hb : 1 ≤ b)
    (bound : ∀ p ∈ l, p.1 ≤ b) : cutoff l ≤ b := by
  rcases List.mem_cons.mp (greatest_spec (List.cons_ne_nil 1 (l.map Prod.fst))).1 with h | h
  · exact h.le.trans hb
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
  exact eq.ge.trans (bound p hp)

abbrev encRequest := encProd encUnary encUnary

variable {X : Type} {src : X ↪ List Bool} {f : X → ℕ}

theorem cutoff_poly {l : X → List (ℕ × ℕ)}
    (hl : ComputableInPolyTime l src (encList encRequest)) :
    ComputableInPolyTime (fun x => cutoff (l x)) src encUnary := by
  apply greatest_poly
  have first : ComputableInPolyTime (fun x => (l x).map Prod.fst) src (encList encUnary) := by
    apply mapWithInput hl
    exact (fst encUnary encUnary).comp (snd src encRequest)
  exact (cons encUnary).comp ((const 1).prod first)

def graphWidth (J : ℕ) := (start J + 2*J).choose 2 + 1

theorem graphWidth_poly {J : X → ℕ} (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => graphWidth (J x)) src encUnary := by
  have last := unary_add' (start_poly hJ) (unary_mul' (const 2) hJ)
  simp only [graphWidth, Nat.choose_two_right]
  exact unary_add' (unary_div' (unary_mul' last (unary_sub' last (const 1))) (const 2)) (const 1)

theorem mem_orders {J n : ℕ} : n ∈ orders J ↔ start J ≤ n ∧ n ≤ start J + 2*J := by
  simp only [orders, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h, h'⟩
    exact ⟨n - start J, by omega, by omega⟩

theorem length_orders (J : ℕ) : (orders J).length = 2*J+1 := by simp [orders]

def capAnswers (l : List (ℕ × ℕ)) (answers : List ℕ) : List ℕ :=
  l.map fun p => decodeCap (cutoff l) p.1 p.2 answers

theorem capAnswers_eq (l : List (ℕ × ℕ)) :
    capAnswers l ((orders (cutoff l)).map u) = l.map (Function.uncurry count) := by
  apply List.map_congr_left
  exact fun p hp => decodeCap_eq (cutoff_pos l) (le_cutoff hp) p.2

theorem capAnswers_poly {l : X → List (ℕ × ℕ)} {answers : X → List ℕ}
    (hl : ComputableInPolyTime l src (encList encRequest))
    (ha : ComputableInPolyTime answers src (encList encNat)) :
    ComputableInPolyTime (fun x => capAnswers (l x) (answers x)) src (encList encNat) := by
  unfold capAnswers
  apply mapWithInput hl
  have input := fst src encRequest
  have query := snd src encRequest
  exact decodeCap_poly ((cutoff_poly hl).comp input) ((fst encUnary encUnary).comp query)
    ((snd encUnary encUnary).comp query) (ha.comp input)

/-- The requested table entry is N! F(N,c) on the single unary input
obtained by pairing N and c. -/
noncomputable def unaryCount := Function.uncurry count ∘ UnaryPair.unpack

/-- Section 7. Unpack all capped requests before taking their maximum.
The entire list then uses a single interval of graph orders. -/
def graphBatchUnary (r : Batch src encUnary f unaryCount) : Batch src encUnary f u :=
  let requests := fun x => (r.queries x).map UnaryPair.unpack
  have planned : ComputableInPolyTime requests src (encList encRequest) :=
    (map UnaryPair.unpack_poly).comp r.queries_poly
  { queries x := orders (cutoff (requests x))
    width x := graphWidth (cutoff (requests x))
    decode p := r.decode (p.1, capAnswers (requests p.1) p.2)
    queries_poly := orders_poly (cutoff_poly planned)
    width_poly := graphWidth_poly (cutoff_poly planned)
    decode_poly := by
      have input := fst src (encList encNat)
      exact r.decode_poly.comp (input.prod
        (capAnswers_poly (planned.comp input) (snd src (encList encNat))))
    size _ n hn := (graph_bits n).trans
      (Nat.add_le_add_right (Nat.choose_le_choose _ (mem_orders.mp hn).2) _)
    correct x := by
      rw [capAnswers_eq]
      unfold requests
      rw [List.map_map]
      exact r.correct x }

def graphBatch (r : Batch src encRequest f (Function.uncurry count)) :
    Batch src encUnary f u := graphBatchUnary (UnaryPair.batch r)

theorem graphBatch_queries (r : Batch src encRequest f (Function.uncurry count)) (x : X) :
    (graphBatch r).queries x = orders (cutoff (r.queries x)) := by
  simp [graphBatch,graphBatchUnary,UnaryPair.batch, List.map_map,Function.comp_def]

end GraphCounting.Wilf.Capped
