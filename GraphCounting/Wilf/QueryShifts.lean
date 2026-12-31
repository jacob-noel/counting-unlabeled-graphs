module

public import GraphCounting.Wilf.QueryCells
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # One bound for both sides of inclusion-exclusion

Only the original sizes determine the marker primes. The shifted counts
can only decrease. Only the shifts within the coordinate bounds and
of the specified parity generate requests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset Turing.MultiTapeTM ComputableInPolyTime Markers

variable {X ι : Type} [Fintype ι] [LinearOrder ι] {src : X ↪ List Bool}
  {B d : X → ℕ} {ok : X → Prop} {S K h : X → ι → ℕ} {A : X → ι × ι → ℕ}

theorem marked_batch
    (hb : ComputableInPolyTime B src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (hh : ∀ i, ComputableInPolyTime (fun x => h x i) src encUnary)
    (pos : ∀ x, 0 < B x) (sb : ∀ x i, S x i ≤ B x)
    (bb : ∀ x, ok x → B x ≤ boxBound (d x))
    (kb : ∀ x, ok x → ∀ i, K x i ≤ boxBound (d x)) :
    Bounded src ok (fun x => capBound (Fintype.card ι) (d x)) (fun x => markedCell (S x) (K x) (A x) (h x)) := by
  have added := newPairs_poly (K := fun x => K x - h x) (h := h)
    (fun i => unary_sub' (hk i) (hh i)) hh
  have read := positive_batch (ok := ok) (d := d)
    (S := fun x => S x - h x) (K := fun x => K x - h x)
    (A := fun x => A x - newPairs (K x-h x) (h x)) hb
    (fun i => unary_sub' (hs i) (hh i)) (fun i => unary_sub' (hk i) (hh i))
    (fun a => unary_sub' (ha a) (added a)) pos (fun x i => (Nat.sub_le _ _).trans (sb x i))
    bb (fun x hx i => (Nat.sub_le _ _).trans (kb x hx i))
  have counts := ClassPairs.all_poly univ (fun x i => h x i ≤ S x i ∧ h x i ≤ K x i)
    (fun i => decide_and (unary_le' (hh i) (hs i)) (unary_le' (hh i) (hk i)))
  have matrix := ClassPairs.all_poly (triangle ι)
    (fun x a => newPairs (K x-h x) (h x) a ≤ A x a) (fun a => unary_le' (added a) (ha a))
  have fit : ComputableInPolyTime
      (fun x => decide (fitsShift (S x) (K x) (A x) (h x))) src encBool := by
    apply (bool_and' counts matrix).of_enc_eq
    intro x
    simp [fitsShift]
  have weight := binary_prod_poly univ (a := fun x i => (S x i).choose (h x i))
    (fun i => binary_choose' (hs i) (hh i))
  have weighted := read.post (d := fun p => choices (S p.1) (h p.1) * p.2)
    (binary_mul' (weight.comp (fst src encNat)) (snd src encNat))
  simpa only [decide_eq_true_eq,markedCell] using weighted.select fit

theorem parity_batch
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (hd : ∀ x, 0 < d x)
    (sb : ∀ x, ok x → ∀ i, S x i ≤ boxBound (d x))
    (kb : ∀ x, ok x → ∀ i, K x i ≤ boxBound (d x)) (r : ℕ) :
    Bounded src ok (fun x => capBound (Fintype.card ι) (d x)) (fun x => parityMass (S x) (K x) (A x) r) := by
  have bound := classBound_poly (S := S) hs
  have input := fst src (encPi (Index := ι) encUnary)
  have coord (i : ι) := (pi_apply encUnary i).comp (snd src (encPi encUnary))
  have read := marked_batch (X := X × (ι → ℕ)) (src := encProd src (encPi encUnary))
    (ok := Bounded.within ok (fun x => classBound (S x)+1)) (d := d ∘ Prod.fst)
    (S := S ∘ Prod.fst) (K := K ∘ Prod.fst) (A := A ∘ Prod.fst)
    (h := Prod.snd) (B := (fun x => classBound (S x)) ∘ Prod.fst) (bound.comp input)
    (fun i => (hs i).comp input) (fun i => (hk i).comp input)
    (fun a => (ha a).comp input) coord
    (fun p => lt_of_lt_of_le (by decide) (classBound_spec (S p.1)).1)
    (fun p => (classBound_spec (S p.1)).2)
    (fun p hp => classBound_le (hd p.1) (sb p.1 hp.1))
    (fun p hp => kb p.1 hp.1)
  have parity := unary_mod' (sum_poly univ (a := Prod.snd) coord) (const 2)
  have keep := decide_eq' parity (const r)
  unfold parityMass
  apply Bounded.sum_all (unary_add' bound (const 1)) (fun _ => Nat.succ_pos _)
    (F := fun p => if (∑ i, p.2 i) % 2 = r then markedCell (S p.1) (K p.1) (A p.1) p.2 else 0)
  simpa only [decide_eq_true_eq,Function.comp_def] using read.select keep

theorem cell_batch
    (hs : ∀ i, ComputableInPolyTime (fun x => S x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => K x i) src encUnary)
    (ha : ∀ a, ComputableInPolyTime (fun x => A x a) src encUnary)
    (hd : ∀ x, 0 < d x)
    (sb : ∀ x, ok x → ∀ i, S x i ≤ boxBound (d x))
    (kb : ∀ x, ok x → ∀ i, K x i ≤ boxBound (d x)) :
    Bounded src ok (fun x => capBound (Fintype.card ι) (d x))
      (fun x => cell (S x) (K x) (A x)) := by
  have read := parity_batch (S := S) (K := K) (A := A) hs hk ha hd sb kb
  simpa only [parityMass_eq] using (read 0).sub (read 1)

end GraphCounting.Wilf.Query
