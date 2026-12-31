module

public import GraphCounting.Wilf.AppendixMarkers

/-! # The class cell from either derangement oracle

Use precisely the two-prime markers from §4. For Z the decoder
compensates for the binary shift before applying the common digit test.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Turing.MultiTapeTM ComputableInPolyTime
open Markers Markers.ClassPairs

variable (w : Mode) {X : Type} {src : X ↪ List Bool} {B : X → ℕ}

private theorem restore_poly {n c m v : X → ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hv : ComputableInPolyTime v src encNat) :
    ComputableInPolyTime (fun x => w.restoreLayer (n x) (c x) (m x) (v x)) src encNat := by
  cases w with
  | all => exact hv
  | cross =>
    exact binary_div' (binary_mul' hv (binary_pow' (const 2) (unary_div' hn (const 2))))
      (binary_pow' (const 2) (unary_mul' hc (unary_div' hm (const 2))))

section Finite

variable {r : ℕ} {S K : X → Fin r → ℕ} {A : X → Fin r × Fin r → ℕ}

private theorem positiveBatch (hr : 0 < r) (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x) :
    Nonempty (Batch src (encProd encUnary encUnary)
      (fun x => positiveCell (S x) (K x) (A x)) (Function.uncurry w.table)) := by
  have ok := validSizes_poly hb hs hk
  have n : ComputableInPolyTime (fun x => order (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (volume_poly (classMarker_poly hb) hs) (const 0)
  have c : ComputableInPolyTime (fun x => cap (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (sum_poly univ hk) (const 0)
  have m := period_poly r hb
  have d : ComputableInPolyTime (fun x => loss (B x) (S x) (K x)) src encUnary :=
    ite_decide ok (unary_sub' (unary_mul' m (sum_poly univ hk))
      (volume_poly (classMarker_poly hb) hk)) (const 0)
  let batch := layerBatch w n c m d (fun x => period_ge_two hr (pos x))
    (fun x => order_le hr (pos x) (sb x) _) (fun _ => loss_le _ _ _)
  refine ⟨{
    queries := batch.queries
    width := batch.width
    decode := fun p => decode (B p.1) (S p.1) (K p.1) (A p.1)
      (w.restoreLayer (order (B p.1) (S p.1) (K p.1)) (cap (B p.1) (S p.1) (K p.1))
        (period r (B p.1)) (batch.decode p))
    queries_poly := batch.queries_poly
    width_poly := batch.width_poly
    decode_poly := ?_
    size := batch.size
    correct := ?_
  }⟩
  · have input := fst src (encList encNat)
    exact decode_poly (s := fun p : X × List ℕ => S p.1) (k := fun p => K p.1)
      (a := fun p => A p.1) (hb.comp input) (fun i => (hs i).comp input)
      (fun i => (hk i).comp input) (fun i => (ha i).comp input)
      (restore_poly w (n.comp input) (c.comp input) (m.comp input) batch.decode_poly)
  · intro x
    rw [batch.correct]
    exact decode_eq w hr (pos x) (sb x) _ _

end Finite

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
      (fun x => positiveCell (S x) (K x) (A x)) (Function.uncurry w.table)) := by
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
    exact positiveBatch w Fintype.card_pos hb
      (fun i => hs (e i)) (fun i => hk (e i)) (fun a => ha (e a.1, e a.2))
      pos (fun x i => sb x (e i))

end GraphCounting.Wilf.Appendix
