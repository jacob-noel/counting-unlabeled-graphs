module

public import GraphCounting.Wilf.CappedRecovery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! # A nonadaptive batch for a prescribed loss

At a positive target cap c use J = mc, covering every possible loss.
An empty target contributes the empty type and needs no oracle calls.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Turing.MultiTapeTM ComputableInPolyTime

theorem empty_layer (m : ℕ) : layerCount 0 0 m 0 = 1 := by
  have only : layer 0 0 m 0 = {0} := by
    ext s
    rw [mem_layer, Finset.mem_singleton]
    refine ⟨fun h => Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.2.1), ?_⟩
    rintro rfl
    simp [Padding.slotLoss]
  simp [layerCount, only, Membership.M, Membership.fixedGraphs, z, E, G, H, orderedSum]

def layerQueries (n c m : ℕ) : List (ℕ × ℕ) :=
  if c = 0 then [] else requests m (m*c-n) (m*c)

def layerDecode (n c m d : ℕ) (answers : List ℕ) : ℕ :=
  if c = 0 then 1 else decodeLayer m (m*c-n) c (m*c) d (fun i => answers.getD i 0)

def lastOrder (m J : ℕ) : ℕ := m * (start J + 2*J)

def layerWidth (m J : ℕ) : ℕ :=
  let v := lastOrder m J
  (v*v+1) + (v*v+1)

theorem layerOrder_le {n c m : ℕ} {a : ℕ × ℕ} (ha : a ∈ layerQueries n c m) :
    a.1 ≤ lastOrder m (m*c) := by
  unfold layerQueries at ha
  split at ha
  · simp at ha
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hC
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left m
    (Nat.add_le_add_left (Nat.le_of_lt_succ (List.mem_range.mp hi)) _))

theorem count_size {n v : ℕ} (hn : n ≤ v) (c : ℕ) :
    (count n c).size ≤ (v*v+1) + (v*v+1) := by
  refine (Nat.size_le_size (count_le n c)).trans ((Nat.size_mul_le _ _).trans ?_)
  apply Nat.add_le_add
  · exact (Nat.size_factorial_le n).trans
      (Nat.add_le_add_right (Nat.mul_le_mul hn ((Nat.size_le_self n).trans hn)) _)
  · exact (u_size n).trans (Nat.add_le_add_right (Nat.mul_le_mul hn hn) _)

theorem layerDecode_eq {n c m d : ℕ} (pos : 0 < m) (size : n ≤ m*c) (loss : d ≤ m*c) :
    layerDecode n c m d ((layerQueries n c m).map (Function.uncurry count)) =
      layerCount n c m d := by
  by_cases hc : c = 0
  · subst c
    simp only [Nat.mul_zero, nonpos_iff_eq_zero] at size loss
    simp [layerDecode, size, loss, empty_layer]
  rw [layerDecode, layerQueries, ite_eq_right hc, ite_eq_right hc]
  exact requests_eq pos (Nat.add_sub_of_le size)
    (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hc)) (Nat.sub_le _ _) loss

section Time

variable {X : Type} {src : X ↪ List Bool} {n c m J d : X → ℕ}

theorem lastOrder_poly (hm : ComputableInPolyTime m src encUnary)
    (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => lastOrder (m x) (J x)) src encUnary :=
  unary_mul' hm (unary_add' (start_poly hJ) (unary_mul' (const 2) hJ))

theorem layerWidth_poly (hm : ComputableInPolyTime m src encUnary)
    (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => layerWidth (m x) (J x)) src encUnary := by
  have v := lastOrder_poly hm hJ
  have side := unary_add' (unary_mul' v v) (const 1)
  exact unary_add' side side

theorem layerQueries_poly (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary) :
    ComputableInPolyTime (fun x => layerQueries (n x) (c x) (m x)) src
      (encList (encProd encUnary encUnary)) := by
  have cutoff := unary_mul' hm hc
  have queries := requests_poly hm (unary_sub' cutoff hn) cutoff
  apply ((unary_le.comp (hc.prod (const 0))).ite (const []) queries).of_enc_eq
  intro x
  simp only [layerQueries, Function.comp_apply, decide_eq_true_eq, nonpos_iff_eq_zero]

theorem layerDecode_poly {answers : X → List ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary)
    (ha : ComputableInPolyTime answers src (encList encNat)) :
    ComputableInPolyTime (fun x => layerDecode (n x) (c x) (m x) (d x) (answers x))
      src encNat := by
  have cutoff := unary_mul' hm hc
  have value := decodeLayer_poly hm (unary_sub' cutoff hn) hc cutoff hd
    (reply := fun x i => (answers x).getD i 0)
    (listGetDWithInput (ha.comp (fst src encUnary)) (snd src encUnary) 0)
  apply ((unary_le.comp (hc.prod (const 0))).ite (const 1) value).of_enc_eq
  intro x
  simp only [layerDecode, Function.comp_apply, decide_eq_true_eq, nonpos_iff_eq_zero]

/-- The external parameters may depend on any encoded input, including
a split and an inclusion-exclusion shift in the class-table reduction. -/
@[macro_inline] def layerBatch (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary)
    (pos : ∀ x, 0 < m x) (size : ∀ x, n x ≤ m x * c x) (loss : ∀ x, d x ≤ m x * c x) :
    Batch src (encProd encUnary encUnary)
      (fun x => layerCount (n x) (c x) (m x) (d x)) (Function.uncurry count) where
  queries x := layerQueries (n x) (c x) (m x)
  width x := layerWidth (m x) (m x * c x)
  decode p := layerDecode (n p.1) (c p.1) (m p.1) (d p.1) p.2
  queries_poly := layerQueries_poly hn hc hm
  width_poly := layerWidth_poly hm (unary_mul' hm hc)
  decode_poly := by
    have input := fst src (encList encNat)
    exact layerDecode_poly (hn.comp input) (hc.comp input) (hm.comp input)
      (hd.comp input) (snd src (encList encNat))
  size _ _ ha := count_size (layerOrder_le ha) _
  correct x := layerDecode_eq (pos x) (size x) (loss x)

end Time

end GraphCounting.Wilf.Capped
