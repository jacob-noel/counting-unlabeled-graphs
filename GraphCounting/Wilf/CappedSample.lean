module

public import GraphCounting.Wilf.CappedDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # One algorithm for both applications of the padding lemma

Write j for the nonnegative offset −ρ. Index samples by their position
in the interval so the same replies serve different losses and caps.
All queries and target parameters use unary encodings. Replies and
the reconstructed numerators use binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Turing.MultiTapeTM ComputableInPolyTime

def start (J : ℕ) : ℕ := 256 * (J+1)^2

def orders (J : ℕ) : List ℕ := (List.range (2*J+1)).map (start J + ·)

def requests (m j J : ℕ) : List (ℕ × ℕ) :=
  (orders J).map fun c => (m*c-j, c)

def sample (m j J d i reply : ℕ) : ℤ :=
  let c := start J + i
  digit (m*c-j) c m J d reply

def decodeLayer (m j c J d : ℕ) (reply : ℕ → ℕ) : ℕ :=
  recover (m*c-j) c m J d
    (interpolate (start J) d c (fun i => sample m j J d i (reply i)))

/-- A graph reply at order C represents the numerator C! u(C). -/
def decodeCap (J n c : ℕ) (answers : List ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n+1), if n-c ≤ d then
    decodeLayer 1 0 n J d (fun i => (start J+i).factorial * answers.getD i 0) else 0

section Time

variable {X : Type} {src : X ↪ List Bool} {n c m j J d i y : X → ℕ}

theorem start_poly (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => start (J x)) src encUnary :=
  unary_mul' (const 256) ((unary_pow 2).comp (unary_add' hJ (const 1)))

theorem orders_poly (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => orders (J x)) src (encList encUnary) := by
  unfold orders
  apply mapWithInput (range.comp (unary_add' (unary_mul' (const 2) hJ) (const 1)))
  exact unary_add' ((start_poly hJ).comp (fst src encUnary)) (snd src encUnary)

theorem requests_poly (hm : ComputableInPolyTime m src encUnary)
    (hj : ComputableInPolyTime j src encUnary) (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => requests (m x) (j x) (J x)) src
      (encList (encProd encUnary encUnary)) := by
  unfold requests
  apply mapWithInput (orders_poly hJ)
  have input := fst src encUnary
  have cap := snd src encUnary
  exact (unary_sub' (unary_mul' (hm.comp input) cap) (hj.comp input)).prod cap

theorem scale_poly (hJ : ComputableInPolyTime J src encUnary) :
    ComputableInPolyTime (fun x => scale (J x)) src encNat :=
  binary_mul' (binary_factorial.comp (unary_mul' (const 4) hJ))
    (binary_pow' (const 2) (unary_mul' (const 8) ((unary_pow 2).comp hJ)))

theorem reference_poly (hm : ComputableInPolyTime m src encUnary)
    (hc : ComputableInPolyTime c src encUnary) :
    ComputableInPolyTime (fun x => Padding.reference (m x) (c x)) src encUnary := by
  simp only [Padding.reference, Nat.choose_two_right]
  have pairs := unary_div' (unary_mul' hc (unary_sub' hc (const 1))) (const 2)
  exact unary_add' (unary_mul' hm pairs) (unary_mul' hc (unary_div' hm (const 2)))

theorem digit_poly (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hJ : ComputableInPolyTime J src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hy : ComputableInPolyTime y src encNat) :
    ComputableInPolyTime (fun x => digit (n x) (c x) (m x) (J x) (d x) (y x)) src encNat := by
  have boost := binary_mul' (binary_pow' (const 2) (unary_mul' hc hJ)) (scale_poly hJ)
  have copies := binary_pow' (unary_to_binary.comp hm) hc
  have factor := binary_mul' (binary_mul' boost copies) (binary_factorial.comp hc)
  have denom := binary_mul' (binary_factorial.comp hn)
    (binary_pow' (const 2) (reference_poly hm hc))
  have digits := binary_div' (binary_mul' factor hy) denom
  have radix := binary_pow' (const 2) hc
  exact binary_mod' (binary_div' digits (binary_pow' radix (unary_sub' hJ hd))) radix

theorem recover_poly (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime c src encUnary) (hm : ComputableInPolyTime m src encUnary)
    (hJ : ComputableInPolyTime J src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hy : ComputableInPolyTime y src encNat) :
    ComputableInPolyTime (fun x => recover (n x) (c x) (m x) (J x) (d x) (y x)) src encNat := by
  have num := binary_mul' (binary_mul' hy (binary_factorial.comp hn))
    (binary_pow' (const 2) (reference_poly hm hc))
  have copies := binary_pow' (unary_to_binary.comp hm) hc
  have weights := binary_mul' (binary_mul' (scale_poly hJ) copies) (binary_factorial.comp hc)
  exact binary_div' num (binary_mul' weights (binary_pow' (const 2) (unary_mul' hc hd)))

theorem decodeLayer_poly {reply : X → ℕ → ℕ} (hm : ComputableInPolyTime m src encUnary)
    (hj : ComputableInPolyTime j src encUnary) (hc : ComputableInPolyTime c src encUnary)
    (hJ : ComputableInPolyTime J src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hr : ComputableInPolyTime (fun p : X × ℕ => reply p.1 p.2) (encProd src encUnary) encNat) :
    ComputableInPolyTime (fun x => decodeLayer (m x) (j x) (c x) (J x) (d x) (reply x))
      src encNat := by
  unfold decodeLayer
  apply recover_poly (unary_sub' (unary_mul' hm hc) hj) hc hm hJ hd
  apply interpolate_poly (start_poly hJ) hd hc
  have input := fst src encUnary
  have cap := unary_add' ((start_poly hJ).comp input) (snd src encUnary)
  have order := unary_sub' (unary_mul' (hm.comp input) cap) (hj.comp input)
  exact intBin_natCast.comp
    (digit_poly order cap (hm.comp input) (hJ.comp input) (hd.comp input) hr)

theorem decodeCap_poly {answers : X → List ℕ} (hJ : ComputableInPolyTime J src encUnary)
    (hn : ComputableInPolyTime n src encUnary) (hc : ComputableInPolyTime c src encUnary)
    (ha : ComputableInPolyTime answers src (encList encNat)) :
    ComputableInPolyTime (fun x => decodeCap (J x) (n x) (c x) (answers x)) src encNat := by
  simp only [decodeCap, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  apply binary_sum.comp
  apply mapWithInput (range.comp (unary_add' hn (const 1)))
  have input := fst src encUnary
  have loss := snd src encUnary
  have base := input.comp (fst (encProd src encUnary) encUnary)
  have i := snd (encProd src encUnary) encUnary
  have replies := binary_mul' (binary_factorial.comp
    (unary_add' ((start_poly hJ).comp base) i)) (listGetDWithInput (ha.comp base) i 0)
  have layer := decodeLayer_poly (const 1) (const 0) (hn.comp input) (hJ.comp input) loss
    (reply := fun (p : X × ℕ) i => (start (J p.1)+i).factorial * (answers p.1).getD i 0) replies
  have keep := unary_le.comp (((unary_sub' hn hc).comp input).prod loss)
  apply (keep.ite layer (const 0)).of_enc_eq
  intro x
  simp only [Function.comp_apply, decide_eq_true_eq]

end Time

end GraphCounting.Wilf.Capped
