module

public import GraphCounting.Wilf.DegreeReflectionAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Time for one transfer

The machine scans an ordered list of candidate prefix lengths. Each
test computes a sum of signed unit steps. The stored graph is an
adjacency matrix of unary dimensions.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encBoard := encList (encList encBool)
abbrev encMove := encProd encUnary (encProd encUnary encUnary)

variable {X : Type} {src : X ↪ List Bool} {n u v i j k : X → ℕ} {c : X → ℤ}
  {B : X → Board} {m : X → Move} {b d : X → List ℕ}

theorem first_time {p : X → ℕ → Prop} [∀ x, DecidablePred (p x)]
    (hn : ComputableInPolyTime n src encUnary)
    (hp : ComputableInPolyTime (fun a => decide (p a.1 a.2)) (encProd src encUnary) encBool) :
    ComputableInPolyTime (fun x => first (n x) (p x)) src encUnary := by
  have list := filterWithInput (test := fun x i => decide (p x i)) (range.comp hn) hp
  have append := (snoc encUnary).comp (list.prod hn)
  refine (listGetDWithInput append (const 0) 0).of_enc_eq fun x => congrArg encUnary ?_
  symm
  change (((List.range (n x)).filter fun i => decide (p x i)) ++ [n x]).getD 0 0 = _
  unfold first
  cases (List.range (n x)).filter fun i => decide (p x i) <;> rfl

theorem read_time (hB : ComputableInPolyTime B src encBoard)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => read (B x) (i x) (j x)) src encBool :=
  listGetDWithInput (listGetDWithInput hB hi []) hj false

theorem make_time {f : X → ℕ → ℕ → Bool} (hn : ComputableInPolyTime n src encUnary)
    (hf : ComputableInPolyTime (fun p => f p.1.1 p.1.2 p.2)
      (encProd (encProd src encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => make (n x) (f x)) src encBoard := by
  apply mapWithInput (range.comp hn)
  apply mapWithInput (range.comp (hn.comp (fst src encUnary)))
  exact hf

theorem digits_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => digits (n x) (B x)) src (encList encUnary) := by
  apply mapWithInput (range.comp hn)
  apply unary_sum.comp
  apply mapWithInput (range.comp (hn.comp (fst src encUnary)))
  have p := fst (encProd src encUnary) encUnary
  exact (read_time (hB.comp p.fst') p.snd' (snd _ encUnary)).ite (const 1) (const 0)

theorem prefix_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (hu : ComputableInPolyTime u src encUnary)
    (hv : ComputableInPolyTime v src encUnary) (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => prefixSum (n x) (B x) (u x) (v x) (k x)) src encIntBin := by
  apply intBin_sum.comp
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  have index := snd src encUnary
  apply ite_decide (unary_lt' index (hk.comp p)) _ (const 0)
  apply ite_decide _ (const 0)
  · exact intBin_sub' ((read_time (hB.comp p) (hu.comp p) index).ite (const 1) (const 0))
      ((read_time (hB.comp p) (hv.comp p) index).ite (const 1) (const 0))
  · exact bool_or' (unary_beq index (hu.comp p)) (unary_beq index (hv.comp p))

theorem crossing_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (hu : ComputableInPolyTime u src encUnary)
    (hv : ComputableInPolyTime v src encUnary) (hc : ComputableInPolyTime c src encIntBin) :
    ComputableInPolyTime (fun x => crossing (n x) (B x) (u x) (v x) (c x)) src encUnary := by
  apply first_time (unary_add' hn (const 1))
  have p := fst src encUnary
  exact decide_eq' (prefix_time (hn.comp p) (hB.comp p) (hu.comp p)
    (hv.comp p) (snd _ encUnary)) (hc.comp p)

theorem change_time (hu : ComputableInPolyTime u src encUnary)
    (hv : ComputableInPolyTime v src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => change (u x) (v x) (k x) (i x) (j x)) src encUnary := by
  apply ite_decide _ (ite_decide (unary_beq hi hu) hv (ite_decide (unary_beq hi hv) hu hi)) hi
  simp only [Ne]
  exact bool_and' (unary_lt' hj hk)
    (bool_and' (bool_not.comp (unary_beq hj hu)) (bool_not.comp (unary_beq hj hv)))

theorem swap_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (hu : ComputableInPolyTime u src encUnary)
    (hv : ComputableInPolyTime v src encUnary) (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => swap (n x) (B x) (u x) (v x) (k x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  exact read_time (hB.comp p.fst')
    (change_time (hu.comp p.fst') (hv.comp p.fst') (hk.comp p.fst') i j)
    (change_time (hu.comp p.fst') (hv.comp p.fst') (hk.comp p.fst') j i)

theorem perform_time (back : Bool) (hn : ComputableInPolyTime n src encUnary)
    (hm : ComputableInPolyTime m src encMove) (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => perform (n x) back (m x) (B x)) src encBoard := by
  have u := hm.fst'
  have v := hm.snd'.fst'
  have c := intBin_natCast.comp (unary_to_binary.comp hm.snd'.snd')
  have signed := (const (encIn := src) (encOut := encBool) back).ite (intBin_neg.comp c) c
  have k := crossing_time hn hB u v signed
  apply ite_decide _ (swap_time hn hB u v k)
  · apply make_time hn
    have p := fst (encProd src encUnary) encUnary
    exact read_time (hB.comp p.fst') p.snd' (snd _ encUnary)
  · exact bool_and' (unary_lt' u hn) (unary_lt' v hn)

theorem excess_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary)) :
    ComputableInPolyTime (fun x => excess (n x) (b x) (d x)) src encUnary := by
  apply first_time hn
  have p := fst src encUnary
  have i := snd src encUnary
  exact unary_lt' (listGetDWithInput (hb.comp p) i 0) (listGetDWithInput (hd.comp p) i 0)

theorem choose_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary)) :
    ComputableInPolyTime (fun x => choose (n x) (b x) (d x)) src encMove := by
  have u := excess_time hn hb hd
  have v := excess_time hn hd hb
  have a := unary_sub' (listGetDWithInput hd u 0) (listGetDWithInput hb u 0)
  have c := unary_sub' (listGetDWithInput hb v 0) (listGetDWithInput hd v 0)
  exact u.prod (v.prod (unary_min.comp (a.prod c)))

theorem tick_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary)) :
    ComputableInPolyTime (fun x => tick (n x) (b x) (d x)) src (encList encUnary) := by
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  have i := snd src encUnary
  have m := (choose_time hn hb hd).comp p
  have a := listGetDWithInput (hd.comp p) i 0
  exact unary_min.comp ((hn.comp p).prod (ite_decide (unary_beq i m.fst')
    (unary_sub' a m.snd'.snd') (ite_decide (unary_beq i m.snd'.fst')
      (unary_add' a m.snd'.snd') a)))

end GraphCounting.Wilf.Degrees.Reflection.Machine
