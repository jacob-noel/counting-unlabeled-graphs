module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The fixed-width fields of a signed copy

The first four digits give the copy index and the two list lengths.
The first list occupies n+1 digits. The last list occupies two blocks
of n digits, one for the low digits and one for the high digits.
Zero padding preserves the lengths recorded in the header.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Small := ℕ × List ℕ × List ℕ
abbrev encSmall := encProd encUnary (encProd (encList encUnary) (encList encUnary))

def SmallFits (n q : ℕ) (a : Small) : Prop :=
  a.1 < q^2 ∧ a.2.1.length ≤ n+1 ∧ (∀ j ∈ a.2.1, j < q) ∧
    a.2.2.length ≤ n ∧ (∀ j ∈ a.2.2, j < q^2)

def pad (k : ℕ) (xs : List ℕ) := xs ++ List.replicate (k-xs.length) 0

def smallFields (n q : ℕ) (a : Small) : List ℕ :=
  let w := pad n a.2.2
  a.1 % q :: a.1 / q :: a.2.1.length :: a.2.2.length ::
    (pad (n+1) a.2.1 ++ (w.map (· % q) ++ w.map (· / q)))

def readSmall (n q : ℕ) (l : List ℕ) : Small :=
  let body := l.drop 4
  let digits := body.drop (n+1)
  let w := ((digits.take n).zip (digits.drop n)).map fun j => j.1 + q*j.2
  (l.getD 0 0 + q*l.getD 1 0,body.take (l.getD 2 0),w.take (l.getD 3 0))

section Correctness

variable {n q : ℕ} {a : Small}

private theorem pad_length {xs : List ℕ} (le : xs.length ≤ n) :
    (pad n xs).length = n := by
  rw [pad,List.length_append,List.length_replicate,Nat.add_sub_of_le le]

theorem smallFields_length (_hq : n+1 < q) (fit : SmallFits n q a) :
    (smallFields n q a).length = 3*n+5 := by
  simp only [smallFields,List.length_cons,List.length_append,List.length_map,
    pad_length fit.2.1,pad_length fit.2.2.2.1]
  omega

theorem smallFields_lt (hq : n+1 < q) (fit : SmallFits n q a) :
    ∀ j ∈ smallFields n q a, j < q := by
  have pos : 0 < q := by omega
  have high {j : ℕ} (lt : j < q^2) : j / q < q :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← Nat.pow_two])
  obtain ⟨hi,hx,dx,hw,dw⟩ := fit
  intro j hj
  simp only [smallFields,pad,List.mem_cons,List.mem_append,List.mem_map,List.mem_replicate] at hj
  rcases hj with rfl | rfl | rfl | rfl | h | ⟨t,_,rfl⟩ | ⟨t,h,rfl⟩
  · exact Nat.mod_lt _ pos
  · exact high hi
  · exact lt_of_le_of_lt hx hq
  · omega
  · rcases h with h | ⟨_,rfl⟩
    · exact dx _ h
    · exact pos
  · exact Nat.mod_lt _ pos
  · rcases h with h | ⟨_,rfl⟩
    · exact high (dw _ h)
    · simpa using pos

theorem readSmall_eq (_hq : n+1 < q) (fit : SmallFits n q a) :
    readSmall n q (smallFields n q a) = a := by
  rcases a with ⟨i,xs,w⟩
  let x := pad (n+1) xs
  let y := pad n w
  have hx : x.length = n+1 := pad_length fit.2.1
  have hy : (y.map (· % q)).length = n := by rw [List.length_map,pad_length fit.2.2.2.1]
  let digits := y.map (· % q) ++ y.map (· / q)
  have xs_eq : (x ++ digits).take xs.length = xs := by
    rw [List.take_append_of_le_length (fit.2.1.trans_eq hx.symm)]
    exact List.take_left
  have rest : (x ++ digits).drop (n+1) = digits := hx ▸ List.drop_left
  have low : digits.take n = y.map (· % q) := hy ▸ List.take_left
  have high : digits.drop n = y.map (· / q) := hy ▸ List.drop_left
  have join : ((digits.take n).zip (digits.drop n)).map (fun j => j.1 + q*j.2) = y := by
    rw [low,high,List.zip_map',List.map_map]
    simp [Function.comp_def,Nat.mod_add_div]
  simp only [readSmall,smallFields,List.getD_cons_succ,List.getD_cons_zero,
    List.drop_succ_cons,List.drop_zero]
  rw [Nat.mod_add_div,xs_eq,rest,join,show y.take w.length = w from List.take_left]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n q : X → ℕ} {a : X → Small} {l : X → List ℕ}

private theorem pad_time (hn : ComputableInPolyTime n src encUnary)
    (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => pad (n x) (l x)) src (encList encUnary) :=
  listAppend' hl (replicate (unary_sub' hn hl.length_list') (const 0))

theorem smallFields_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (ha : ComputableInPolyTime a src encSmall) :
    ComputableInPolyTime (fun x => smallFields (n x) (q x) (a x)) src (encList encUnary) := by
  have xs := ha.snd'.fst'
  have w := ha.snd'.snd'
  have digits := pad_time hn w
  have t := snd src encUnary
  have base := hq.comp (fst src encUnary)
  have body := listAppend' (pad_time (unary_add' hn (const 1)) xs)
    (listAppend' (mapWithInput (f := fun x j => j % q x) digits (unary_mod' t base))
      (mapWithInput (f := fun x j => j / q x) digits (unary_div' t base)))
  have add := cons encUnary
  have lists := add.comp (xs.length_list'.prod (add.comp (w.length_list'.prod body)))
  exact add.comp ((unary_mod' ha.fst' hq).prod (add.comp ((unary_div' ha.fst' hq).prod lists)))

theorem readSmall_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (hl : ComputableInPolyTime l src (encList encUnary)) :
    ComputableInPolyTime (fun x => readSmall (n x) (q x) (l x)) src encSmall := by
  have field := fun i => listGetDWithInput hl (const i) 0
  have index := unary_add' (field 0) (unary_mul' hq (field 1))
  have body := listDropWithInput hl (const 4)
  have digits := listDropWithInput body (unary_add' hn (const 1))
  have pairs := (zip encUnary encUnary).comp
    ((listTakeWithInput digits hn).prod (listDropWithInput digits hn))
  refine index.prod ((listTakeWithInput body (field 2)).prod (listTakeWithInput ?_ (field 3)))
  apply mapWithInput pairs
  have j := snd src (encProd encUnary encUnary)
  exact unary_add' j.fst' (unary_mul' (hq.comp (fst _ _)) j.snd')

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
