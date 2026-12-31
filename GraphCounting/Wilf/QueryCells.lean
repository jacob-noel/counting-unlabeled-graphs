module

public import GraphCounting.Wilf.QueryBounded

/-! # Requests of the two-prime marker construction

Keep track of the order at the call to the layer decoder, before
the subsequent sums over shifts and record coordinates.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Turing.MultiTapeTM ComputableInPolyTime Markers Markers.ClassPairs

variable {X : Type} {src : X ↪ List Bool} {B d : X → ℕ} {ok : X → Prop}

section FiniteClasses

variable {r : ℕ} {S K : X → Fin r → ℕ} {A : X → Fin r × Fin r → ℕ}

theorem fin_batch (hr : 0 < r) (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x)
    (bb : ∀ x, ok x → B x ≤ boxBound (d x))
    (kb : ∀ x, ok x → ∀ i, K x i ≤ boxBound (d x)) :
    Bounded src ok (fun x => capBound r (d x))
      (fun x => positiveCell (S x) (K x) (A x)) := by
  obtain ⟨b, requests⟩ := positiveBatch_queries hr hb hs hk ha pos sb
  refine ⟨b, ?_⟩
  intro x hx p hp
  rw [requests x] at hp
  exact request_bound (period_pos hr (pos x)) (period_bound hr (pos x) (bb x hx))
    (shifted_cap (B x) (S x) (K x) (kb x hx)) hp

end FiniteClasses

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {S K : X → ι → ℕ} {A : X → ι × ι → ℕ}

theorem positive_batch (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x)
    (bb : ∀ x, ok x → B x ≤ boxBound (d x))
    (kb : ∀ x, ok x → ∀ i, K x i ≤ boxBound (d x)) :
    Bounded src ok (fun x => capBound (Fintype.card ι) (d x))
      (fun x => positiveCell (S x) (K x) (A x)) := by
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
    }, by simp⟩
  | inr _ =>
    let e := Fintype.orderIsoFinOfCardEq ι (rfl : Fintype.card ι = Fintype.card ι)
    simp only [positiveCell_reindex e]
    exact fin_batch Fintype.card_pos hb
      (fun i => hs (e i)) (fun i => hk (e i)) (fun a => ha (e a.1, e a.2))
      pos (fun x i => sb x (e i)) bb (fun x hx i => kb x hx (e i))

end GraphCounting.Wilf.Query
