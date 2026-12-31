module

public import GraphCounting.Wilf.Membership.PartitionWords
public import GraphCounting.Wilf.PaddingQueries
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! # Exact arithmetic on partition witnesses

The list has at most n(n+1) entries even when the witness is invalid.
The gcd sums and the exponent of two use unary arithmetic. The
centralizer order and graph count use binary arithmetic throughout.
-/

@[expose] public section

namespace GraphCounting.Wilf.Membership.PartitionWord

open Turing.MultiTapeTM ComputableInPolyTime

theorem width_poly : ComputableInPolyTime width encUnary encUnary :=
  unary_mul' id' (binary_size.comp unary_to_binary)

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}
    {l : X → List ℕ}

theorem pieces_poly (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => pieces (n x) (w x)) src (encList encUnary) := by
  unfold pieces copies
  apply flatMapWithInput (range.comp hn)
  have param := fst src encUnary
  have i := snd src encUnary
  have size := binary_size.comp (unary_to_binary.comp (hn.comp param))
  have row := bitsRowWithInput size i (hw.comp param)
  exact replicate (bitsBoundedBinaryValueWithInput (unary_add' (hn.comp param) (const 1))
    (bitsReverse.comp row)) (unary_add' i (const 1))

theorem valid_poly (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => valid (n x) (w x)) src encBool :=
  unary_beq (unary_sum.comp (pieces_poly hn hw)) hn

theorem exponent_poly (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => E (l x : Multiset ℕ)) src encUnary := by
  change ComputableInPolyTime (fun x =>
    (((l x).map fun a => ((l x).map (Nat.gcd a)).sum).sum - (l x).sum) / 2 +
      ((l x).map fun a => a / 2).sum) src encUnary
  apply unary_add'
  · apply unary_div' _ (const 2)
    apply unary_sub' _ (unary_sum.comp hl)
    apply unary_sum.comp
    apply mapWithInput hl
    apply unary_sum.comp
    apply mapWithInput (hl.comp (fst src encUnary))
    exact Padding.gcd_poly (snd' (fst _ encUnary)) (snd _ encUnary)
  · exact unary_sum.comp ((map (unary_div' id' (const 2))).comp hl)

theorem centralizer_list (l : List ℕ) :
    z (l : Multiset ℕ) = l.prod * (l.dedup.map fun i => (l.count i).factorial).prod := by
  have eq : (l : Multiset ℕ).toFinset = l.dedup.toFinset := by ext; simp
  rw [z, eq, List.prod_toFinset _ (List.nodup_dedup _)]
  simp only [Multiset.coe_count, Multiset.prod_coe]

theorem centralizer_poly (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => z (l x : Multiset ℕ)) src encNat := by
  simp_rw [centralizer_list]
  apply binary_mul'
  · have product := binary_prod.comp ((map unary_to_binary).comp hl)
    exact product.of_enc_eq fun x => by simp
  · apply binary_prod.comp
    apply mapWithInput (dedup hl)
    exact binary_factorial.comp (countWithInput (hl.comp (fst src encUnary)) (snd src encUnary))

theorem fixed_poly (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => fixedGraphs (l x : Multiset ℕ)) src encNat :=
  binary_pow' (const 2) (exponent_poly hl)

theorem floor_poly (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => A (l x : Multiset ℕ)) src encNat :=
  binary_div' (fixed_poly hl) (centralizer_poly hl)

end GraphCounting.Wilf.Membership.PartitionWord
