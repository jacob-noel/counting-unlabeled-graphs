module

public import GraphCounting.Wilf.ClassCellTime
public import GraphCounting.Wilf.CappedBatch

/-! # One nonadaptive batch for a class cell

The two-prime construction uses the ordered indices 0,...,r−1.
An order isomorphism numbers any fixed class alphabet once. The
resulting request uses the supplied common bound B at every shift.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {B : X → ℕ}

namespace ClassPairs

variable {r : ℕ} {S K : X → Fin r → ℕ} {A : X → Fin r × Fin r → ℕ}

/-- The list of requests used in the bound of §7. -/
theorem positiveBatch_queries (hr : 0 < r) (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x) :
    ∃ b : Batch src (encProd encUnary encUnary)
      (fun x => positiveCell (S x) (K x) (A x)) (Function.uncurry Capped.count),
      ∀ x, b.queries x = Capped.layerQueries
        (order (B x) (S x) (K x)) (cap (B x) (S x) (K x)) (period r (B x)) := by
  have ok := validSizes_poly hb hs hk
  have n : ComputableInPolyTime (fun x => order (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (volume_poly (classMarker_poly hb) hs) (const 0)
  have c : ComputableInPolyTime (fun x => cap (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (sum_poly univ hk) (const 0)
  have m := period_poly r hb
  have d : ComputableInPolyTime (fun x => loss (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (unary_sub' (unary_mul' m (sum_poly univ hk))
      (volume_poly (classMarker_poly hb) hk)) (const 0)
  let batch := Capped.layerBatch n c m d (fun x => period_pos hr (pos x))
    (fun x => order_le hr (pos x) (sb x) _) (fun _ => loss_le _ _ _)
  refine ⟨{
    queries := batch.queries
    width := batch.width
    decode := fun p => decode (B p.1) (S p.1) (K p.1) (A p.1) (batch.decode p)
    queries_poly := batch.queries_poly
    width_poly := batch.width_poly
    decode_poly := ?_
    size := batch.size
    correct := ?_
  }, fun _ => rfl⟩
  · have input := fst src (encList encNat)
    exact decode_poly (s := fun p : X × List ℕ => S p.1) (k := fun p => K p.1)
      (a := fun p => A p.1) (hb.comp input) (fun i => (hs i).comp input)
      (fun i => (hk i).comp input) (fun i => (ha i).comp input) batch.decode_poly
  · intro x
    rw [batch.correct]
    exact decode_eq hr (pos x) (sb x) _ _

theorem positiveBatch (hr : 0 < r) (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x) :
    Nonempty (Batch src (encProd encUnary encUnary)
      (fun x => positiveCell (S x) (K x) (A x)) (Function.uncurry Capped.count)) := by
  obtain ⟨b,_⟩ := positiveBatch_queries hr hb hs hk ha pos sb
  exact ⟨b⟩

end ClassPairs

section Reindex

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

omit [Fintype ι] [Fintype κ] in
private theorem entry_reindex (e : κ ≃o ι) (f : ι → Multiset ℕ) (a : κ × κ) :
    entry (f ∘ e) a = entry f (e a.1, e a.2) := by
  simp [entry, e.injective.eq_iff]

/-- Transport the upper triangle with its order and the permutation
counts with their classes. -/
theorem positiveCell_reindex (e : κ ≃o ι) (S K : ι → ℕ) (A : ι × ι → ℕ) :
    positiveCell S K A = positiveCell (S ∘ e) (K ∘ e) (fun a => A (e a.1, e a.2)) := by
  unfold positiveCell
  apply sum_nbij' (fun f => f ∘ e) (fun g => g ∘ e.symm)
  · intro f hf
    obtain ⟨mem, eq⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_positiveTuples.mpr fun i => mem_positiveTuples.mp mem (e i), ?_⟩
    intro a ha
    rw [entry_reindex]
    exact eq _ (mem_triangle.mpr (e.monotone (mem_triangle.mp ha)))
  · intro f hf
    obtain ⟨mem, eq⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_positiveTuples.mpr fun i => ?_, ?_⟩
    · simpa using mem_positiveTuples.mp mem (e.symm i)
    · intro a ha
      rw [entry_reindex]
      simpa using eq (e.symm a.1, e.symm a.2) (mem_triangle.mpr (e.symm.monotone (mem_triangle.mp ha)))
  · exact fun f _ => funext fun i => by simp
  · exact fun f _ => funext fun i => by simp
  · exact fun f _ => (e.toEquiv.prod_comp (fun i => Membership.M (S i) (f i))).symm

theorem positiveCell_empty [IsEmpty ι] (S K : ι → ℕ) (A : ι × ι → ℕ) :
    positiveCell S K A = 1 := by
  have one : (positiveTuples S K).filter (fun f => ∀ a ∈ triangle ι, entry f a = A a) =
      {fun _ => 0} := by
    ext f
    rw [mem_filter, mem_positiveTuples, mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _,
      fun _ => ⟨fun i => isEmptyElim i, fun a => isEmptyElim a.1⟩⟩
  rw [positiveCell, one, sum_singleton, prod_of_isEmpty]

end Reindex

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {S K : X → ι → ℕ} {A : X → ι × ι → ℕ}

/-- Lemma 4.2 with parts of size one allowed. The common bound B is
external so the same primes can be retained for inclusion-exclusion. -/
theorem positiveCellBatch (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x) :
    Nonempty (Batch src (encProd encUnary encUnary)
      (fun x => positiveCell (S x) (K x) (A x)) (Function.uncurry Capped.count)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨{
      queries := fun _ => []
      width := fun _ => 0
      decode := fun _ => 1
      queries_poly := const []
      width_poly := const 0
      decode_poly := const 1
      size := by simp
      correct := fun _ => (positiveCell_empty _ _ _).symm
    }⟩
  | inr _ =>
    let e := Fintype.orderIsoFinOfCardEq ι (rfl : Fintype.card ι = Fintype.card ι)
    simp only [positiveCell_reindex e]
    exact ClassPairs.positiveBatch Fintype.card_pos hb
      (fun i => hs (e i)) (fun i => hk (e i)) (fun a => ha (e a.1, e a.2))
      pos (fun x i => sb x (e i))

end GraphCounting.Wilf.Markers
