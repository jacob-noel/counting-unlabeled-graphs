module

public import GraphCounting.Wilf.AppendixWitness
public import GraphCounting.Wilf.Membership.PartitionSum

/-! # Membership of the derangement tables

Identify a permutation by its uniquely encoded cycle type and its
index within the class of that type. For a fixed type, the integer
below M · 2^e splits into a class index and e orbit bits. Verification
only needs the class size and the number of eligible orbits.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PartitionWord

private theorem exponent_poly {X : Type} {src : X ↪ List Bool} {l : X → List ℕ}
    (w : Mode) (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => w.exponent (l x : Multiset ℕ)) src encUnary := by
  cases w with
  | all => exact PartitionWord.exponent_poly hl
  | cross =>
    change ComputableInPolyTime (fun x =>
      (((l x).map fun a => ((l x).map (Nat.gcd a)).sum).sum - (l x).sum) / 2) src encUnary
    apply unary_div' _ (const 2)
    apply unary_sub' _ (unary_sum.comp hl)
    apply unary_sum.comp
    apply mapWithInput hl
    apply unary_sum.comp
    apply mapWithInput (hl.comp (fst src encUnary))
    exact Padding.gcd_poly (snd' (fst _ encUnary)) (snd _ encUnary)

private def multiplicity (w : Mode) (c : ℕ) (x : ℕ × List ℕ) : ℕ :=
  if admissible c x.2 then M x.1 x.2 * 2^w.exponent x.2 else 0

private def checked (w : Mode) (x : (ℕ × ℕ) × List Bool) :=
  PartitionWord.checked (multiplicity w x.1.2) (x.1.1, x.2)

private theorem checked_poly (w : Mode) :
    ComputableInPolyTime (checked w) (encProd (encProd encUnary encUnary) encBits) encNat := by
  let src := encProd (encProd encUnary encUnary) encBits
  have n := fst' (fst (encProd encUnary encUnary) encBits)
  have c := snd' (fst (encProd encUnary encUnary) encBits)
  have b := snd (encProd encUnary encUnary) encBits
  have l := pieces_poly n b
  have length := unary_beq (length_list' l) c
  have bound : ComputableInPolyTime (fun x => (pieces x.1.1 x.2).all (fun a => decide (2 ≤ a)))
      src encBool := by
    apply allWithInput l
    exact unary_le.comp ((const 2).prod (snd src encUnary))
  have mult := binary_div' (binary_factorial.comp n) (centralizer_poly l)
  have count := binary_mul' mult (binary_pow' (const 2) (exponent_poly w l))
  apply ((valid_poly n b).ite ((bool_and' length bound).ite count (const 0)) (const 0)).of_enc_eq
  intro x
  simp [checked, PartitionWord.checked, multiplicity, admissible, List.all_eq_true, M]

theorem table_mem (w : Mode) :
    Function.uncurry w.table ∈ SharpP (encProd encUnary encUnary) := by
  have h := SharpP.sum_bits_mem (mem_SharpP_of_polyTime (checked_poly w))
    (width_poly.comp (fst encUnary encUnary))
  have eq (x : ℕ × ℕ) :
      ∑ b : Fin (width x.1) → Bool, checked w (x, List.ofFn b) = w.table x.1 x.2 := by
    rw [table_witnesses]
    have codes : (∑ s ∈ types x.1 x.2, Nat.card (Witness w x.1 s)) =
        ∑ s ∈ types x.1 x.2, M x.1 s * 2^w.exponent s := by
      refine sum_congr rfl fun s hs => ?_
      rw [Nat.card_congr (witnessCode w hs), Nat.card_fin]
    rw [codes,types,sum_filter]
    exact checked_sum (multiplicity w x.2) x.1 _ fun _ _ => rfl
  convert h using 1
  exact funext fun x => (eq x).symm

theorem D_mem : Function.uncurry D ∈ SharpP (encProd encUnary encUnary) := table_mem .all

theorem Z_mem : Function.uncurry Z ∈ SharpP (encProd encUnary encUnary) := table_mem .cross

end GraphCounting.Wilf.Appendix
