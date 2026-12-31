module

public import GraphCounting.Wilf.LocalDivisionVerifier
public import CslibFrontier.Foundations.Data.BitString.Binary

/-! # From a binary rank to the reader's fixed-width word -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

def wordBits (b r : ℕ) : List Bool := lowBits b r

theorem wordBits_eq {b : ℕ} (w : LocalDivision.Word b) :
    wordBits b (equivFin b w).val = List.ofFn w := by
  rw [wordBits,lowBits_eq_ofFn_equivFin_symm,Equiv.symm_apply_apply]

theorem wordBits_time {X : Type} {src : X ↪ List Bool} {b r : X → ℕ}
    (hb : ComputableInPolyTime b src encUnary) (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => wordBits (b x) (r x)) src encBits :=
  bitsLow hb hr

end GraphCounting.Wilf.Degrees.Reserve.Machine
