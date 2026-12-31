module

public import GraphCounting.Wilf.DegreeTriangle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Polynomial-time passage between a rank and an adjacency matrix -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Binomial

open Turing.MultiTapeTM ComputableInPolyTime Reflection.Machine

variable {X : Type} {src : X ↪ List Bool} {n m r i j : X → ℕ} {B : X → Board}

theorem length_time (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => (n x).choose 2) src encUnary := by
  simp only [Nat.choose_two_right]
  exact unary_div' (unary_mul' hn (unary_sub' hn (const 1))) (const 2)

theorem index_time (hi : ComputableInPolyTime i src encUnary)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => index (i x) (j x)) src encUnary :=
  unary_add' (length_time (unary_max' hi hj)) (unary_min' hi hj)

theorem makeGraph_time (hn : ComputableInPolyTime n src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => makeGraph (n x) (m x) (r x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  exact bool_and' (decide_ne i j) (bit_time (length_time (hn.comp p.fst'))
    (hm.comp p.fst') (hr.comp p.fst') (index_time i j))

theorem edgeAt_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (ht : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => edgeAt (n x) (B x) (i x)) src encBool := by
  apply anyWithInput (range.comp hn)
  apply anyWithInput (range.comp (hn.comp (fst src encUnary)))
  have p := fst (encProd src encUnary) encUnary
  have u := p.snd'
  have v := snd (encProd src encUnary) encUnary
  exact bool_and' (decide_and (unary_lt' u v) (decide_eq' (index_time u v) (ht.comp p.fst')))
    (read_time (hB.comp p.fst') u v)

theorem rankGraph_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => rankGraph (n x) (B x)) src encNat := by
  have p := fst src encUnary
  exact rank_time (f := fun x => edgeAt (n x) (B x)) (length_time hn)
    (edgeAt_time (hn.comp p) (hB.comp p) (snd src encUnary))

end GraphCounting.Wilf.Degrees.Binomial
