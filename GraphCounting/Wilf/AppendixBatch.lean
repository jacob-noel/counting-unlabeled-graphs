module

public import GraphCounting.Wilf.AppendixDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # One nonadaptive interval of derangement queries

The interval and polynomial-time interpolator are shared with the
capped algorithm. Only the input scaling depends on the table.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset GraphCounting.Wilf.Membership
open Capped (start start_large requests orders sample decodeLayer digit packed layerQueries)

variable (w : Mode) {n c m j J d : ℕ}

private theorem sample_volume (hm : 2 ≤ m) (hc : start J ≤ c) : J ≤ m*c := by
  have := start_large J
  have := Nat.mul_le_mul_right c hm
  omega

theorem digit_eq (hm : 2 ≤ m) (size : n+j = m*c) (hJ : m ≤ J) (hc : start J ≤ c)
    (hd : d ≤ J) :
    digit n c m J d (w.adjust m c (w.table n c)) = scaledRow w J m j d c := by
  have pos : 0 < m := by omega
  rw [digit, packed_of_tail w hm size (sample_volume hm hc)
    (fun d => row_nonneg w m j d c) (tail_lt_one w pos hJ hc j)]
  exact descendingDigits_read (fun _ h => scaledRow_lt w pos hJ hc h j) hd

theorem requests_eq (hm : 2 ≤ m) (size : n+j = m*c) (hJ : m ≤ J)
    (hj : j ≤ J) (hd : d ≤ J) :
    decodeLayer m j c J d (fun i => w.adjust m (start J+i)
      (((requests m j J).map (Function.uncurry w.table)).getD i 0)) =
        layerCount w n c m d := by
  have deg := (Nat.mul_le_mul_left 2 hd).trans (start_large J)
  unfold decodeLayer
  rw [show m*c-j = n by omega, ← recover_eq w hm size hd]
  congr 1
  apply interpolate_eq w deg
  intro i hi
  have hc := Nat.le_add_right (start J) i
  have fits := hj.trans (sample_volume hm hc)
  have hi' := hi.trans (Nat.mul_le_mul_left 2 hd)
  dsimp only [sample]
  rw [requests, orders, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi')]
  exact congrArg Nat.cast (digit_eq w hm (Nat.sub_add_cancel fits) hJ hc hd)

def layerDecode (n c m d : ℕ) (answers : List ℕ) : ℕ :=
  if c = 0 then 1 else
    decodeLayer m (m*c-n) c (m*c) d (fun i =>
      w.adjust m (start (m*c)+i) (answers.getD i 0))

theorem empty_layer (m : ℕ) : layerCount w 0 0 m 0 = 1 := by
  have only : layer 0 0 m 0 = {0} := by
    ext s
    rw [mem_layer, Finset.mem_singleton]
    refine ⟨fun h => Multiset.card_eq_zero.mp h.2.1, ?_⟩
    rintro rfl
    simp [Capped.mem_layer, admissible, Padding.slotLoss]
  cases w <;> simp [layerCount, only, M, Mode.score, Mode.exponent, Mode.offset, z]

theorem layerDecode_eq (pos : 2 ≤ m) (size : n ≤ m*c) (loss : d ≤ m*c) :
    layerDecode w n c m d ((layerQueries n c m).map (Function.uncurry w.table)) =
      layerCount w n c m d := by
  by_cases hc : c = 0
  · subst c
    simp only [Nat.mul_zero, nonpos_iff_eq_zero] at size loss
    simp [layerDecode, size, loss, empty_layer]
  rw [layerDecode, layerQueries, ite_eq_right hc, ite_eq_right hc]
  exact requests_eq w pos (Nat.add_sub_of_le size)
    (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hc)) (Nat.sub_le _ _) loss

section Time

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n c m J d y : X → ℕ}

theorem offset_poly (hm : ComputableInPolyTime m src encUnary)
    (hc : ComputableInPolyTime c src encUnary) :
    ComputableInPolyTime (fun x => w.offset (m x) (c x)) src encUnary := by
  cases w with
  | all => exact const 0
  | cross => exact unary_mul' hc (unary_div' hm (const 2))

theorem layerDecode_poly {answers : X → List ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary)
    (ha : ComputableInPolyTime answers src (encList encNat)) :
    ComputableInPolyTime (fun x => layerDecode w (n x) (c x) (m x) (d x) (answers x))
      src encNat := by
  have cutoff := unary_mul' hm hc
  have input := fst src encUnary
  have index := snd src encUnary
  have slots := unary_add' ((Capped.start_poly cutoff).comp input) index
  have adjust := binary_pow' (const 2) (offset_poly w (hm.comp input) slots)
  have value := Capped.decodeLayer_poly hm (unary_sub' cutoff hn) hc cutoff hd
    (reply := fun x i => w.adjust (m x) (start (m x*c x)+i) ((answers x).getD i 0))
    (binary_mul' (listGetDWithInput (ha.comp input) index 0) adjust)
  apply ((unary_le.comp (hc.prod (const 0))).ite (const 1) value).of_enc_eq
  intro x
  simp only [layerDecode, Function.comp_apply, decide_eq_true_eq, nonpos_iff_eq_zero]

@[macro_inline] def layerBatch (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary)
    (pos : ∀ x, 2 ≤ m x) (size : ∀ x, n x ≤ m x * c x) (loss : ∀ x, d x ≤ m x * c x) :
    Batch src (encProd encUnary encUnary)
      (fun x => layerCount w (n x) (c x) (m x) (d x)) (Function.uncurry w.table) where
  queries x := layerQueries (n x) (c x) (m x)
  width x := Capped.layerWidth (m x) (m x * c x)
  decode p := layerDecode w (n p.1) (c p.1) (m p.1) (d p.1) p.2
  queries_poly := Capped.layerQueries_poly hn hc hm
  width_poly := Capped.layerWidth_poly hm (unary_mul' hm hc)
  decode_poly := by
    have input := fst src (encList encNat)
    exact layerDecode_poly w (hn.comp input) (hc.comp input) (hm.comp input)
      (hd.comp input) (snd src (encList encNat))
  size _ a ha := (Nat.size_le_size (table_le w a.1 a.2)).trans
    (Capped.count_size (Capped.layerOrder_le ha) _)
  correct x := layerDecode_eq w (pos x) (size x) (loss x)

end Time

end GraphCounting.Wilf.Appendix
