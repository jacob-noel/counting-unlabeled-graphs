module

public import GraphCounting.Wilf.LagrangeRows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Bit complexity of interpolation

Each product is over a unary range. A factor omitted from the product
is replaced by one. Every intermediate integer, including the common
denominator, is stored in binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.LagrangeRows

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {N k i c : X → ℕ}

private theorem prod_except {f : X × ℕ → ℤ}
    (hk : ComputableInPolyTime k src encUnary) (hi : ComputableInPolyTime i src encUnary)
    (hf : ComputableInPolyTime f (encProd src encUnary) encIntBin) :
    ComputableInPolyTime (fun x => ∏ j ∈ (range (k x + 1)).erase (i x), f (x,j))
      src encIntBin := by
  have skip := decide_eq' (snd src encUnary) (hi.comp (fst src encUnary))
  have term := ite_decide skip (const (1 : ℤ)) hf
  apply (intBin_prod_range term (unary_add' hk (const 1))).of_enc_eq
  intro x
  simp only [← filter_ne',prod_filter,ne_eq,ite_not,Function.comp_apply]

private theorem numerator_poly {z : X → ℤ}
    (hN : ComputableInPolyTime N src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hz : ComputableInPolyTime z src encIntBin) :
    ComputableInPolyTime (fun x => numerator (N x) (k x) (i x) (z x)) src encIntBin :=
  let input := fst src encUnary
  prod_except hk hi (intBin_sub' (hz.comp input)
    (intBin_natCast_unary.comp (unary_add' (hN.comp input) (snd src encUnary))))

private theorem denominator_poly
    (hN : ComputableInPolyTime N src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => denominator (N x) (k x) (i x)) src encIntBin :=
  numerator_poly hN hk hi (intBin_natCast_unary.comp (unary_add' hN hi))

private theorem multiplier_poly
    (hN : ComputableInPolyTime N src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => multiplier (N x) (k x) (i x)) src encIntBin :=
  let input := fst src encUnary
  prod_except hk hi (denominator_poly (hN.comp input) (hk.comp input) (snd src encUnary))

theorem read_poly {samples : X → ℕ → ℤ}
    (hN : ComputableInPolyTime N src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hc : ComputableInPolyTime c src encUnary)
    (hs : ComputableInPolyTime (fun p : X × ℕ => samples p.1 p.2)
      (encProd src encUnary) encIntBin) :
    ComputableInPolyTime (fun x => read (N x) (k x) (c x) (samples x)) src encNat := by
  have input := fst src encUnary
  have index := snd src encUnary
  have length := unary_add' hk (const 1)
  have divisor := intBin_prod_range
    (denominator_poly (hN.comp input) (hk.comp input) index) length
  have basis := numerator_poly (hN.comp input) (hk.comp input) index
    (intBin_natCast_unary.comp (hc.comp input))
  have factors := multiplier_poly (hN.comp input) (hk.comp input) index
  have term := intBin_mul' (intBin_mul' hs factors) basis
  simp only [read, combine, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact binary_div' (intBin_natAbs.comp (intBin_sum.comp
    (mapWithInput (ComputableInPolyTime.range.comp length) term))) (intBin_natAbs.comp divisor)

end GraphCounting.Wilf.LagrangeRows
