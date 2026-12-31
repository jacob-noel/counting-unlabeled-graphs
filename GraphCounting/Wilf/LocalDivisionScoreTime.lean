module

public import GraphCounting.Wilf.LocalDivisionScore
public import GraphCounting.Wilf.LocalDivisionEvaluateTime

/-! # Uniformity of the unrestricted signed reader -/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Turing.MultiTapeTM ComputableInPolyTime

variable {Y : Type} {input : Y ↪ List Bool} {n h : Y → ℕ}
  {b : Y → Code.Raw} {l : Y → List ℕ}

namespace Code

abbrev encRaw := encProd encBool (encProd encUnary (encProd (encList encUnary) (encList encUnary)))

theorem parse_poly (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun y => parse (n y) (l y)) input encRaw := by
  have tag := unary_beq (listGetDWithInput hl (const 0) 0) (const 1)
  have len := tag.ite (unary_add' hn (const 1)) hn
  have data := listDropWithInput hl (const 3)
  exact tag.prod ((listGetDWithInput hl (const 2) 0).prod
    ((listTakeWithInput data len).prod
      (listTakeWithInput (listDropWithInput data len) (listGetDWithInput hl (const 1) 0))))

theorem write_poly (hn : ComputableInPolyTime n input encUnary)
    (hb : ComputableInPolyTime b input encRaw) :
    ComputableInPolyTime (fun y => write (n y) (b y)) input (encList encUnary) := by
  have cap := hb.fst'.ite hn (unary_add' hn (const 1))
  have u := hb.snd'.snd'.snd'
  have extra := replicate (unary_sub' cap u.length_list') (const (encOut := encUnary) 0)
  have data := listAppend' hb.snd'.snd'.fst' (listAppend' u extra)
  have code := (cons encUnary).comp (hb.snd'.fst'.prod data)
  exact (cons encUnary).comp ((hb.fst'.ite (const 1) (const 0)).prod
    ((cons encUnary).comp (u.length_list'.prod code)))

theorem inRange_poly (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun y => inRange (n y) (l y)) input encBool := by
  apply allWithInput hl
  exact unary_lt' (snd input encUnary) (hn.comp (fst input encUnary))

theorem check_poly (hn : ComputableInPolyTime n input encUnary)
    (hh : ComputableInPolyTime h input encUnary) (hb : ComputableInPolyTime b input encRaw) :
    ComputableInPolyTime (fun y => check (n y) (h y) (b y)) input encBool := by
  have root := hb.snd'.snd'.fst'
  have u := hb.snd'.snd'.snd'
  have m := unary_add' hn (const 1)
  exact hb.fst'.ite
    (bool_and' (bool_and' (bool_and' (unary_beq root.length_list' m)
      (inRange_poly hh root)) (inRange_poly m u)) (Column.valid_poly hn u))
    (bool_and' (bool_and' (bool_and' (unary_beq root.length_list' hn)
      (unary_beq (unary_sum.comp (Column.parts_poly root)) hn))
      (unary_le' u.length_list' hn)) (inRange_poly hh u))

theorem legal_poly (hn : ComputableInPolyTime n input encUnary)
    (hh : ComputableInPolyTime h input encUnary)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun y => legal (n y) (h y) (l y)) input encBool := by
  have p := parse_poly hn hl
  exact bool_and' (decide_eq' (write_poly hn p) hl) (check_poly hn hh p)

end Code

variable {X K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst)
  {d : X → Data K} {project : X → K → ℕ} {x : Y → X}

theorem delta_poly {f : Y → List ℕ → K}
    (hp : ComputableInPolyTime (fun a => project a.1 a.2) (encProd src dst) encNat)
    (hx : ComputableInPolyTime x input src)
    (hf : ComputableInPolyTime (fun a => f a.1 a.2) (encProd input (encList encUnary)) dst)
    (hh : ComputableInPolyTime h input encUnary)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime (fun y => delta (project (x y)) (f y) (h y) (l y)) input encIntBin := by
  apply intBin_sub' (intBin_natCast.comp (hp.comp (hx.prod (hf.comp (id'.prod hl)))))
  apply intBin_sum.comp
  apply mapWithInput (range.comp hh)
  have par := fst input encUnary
  have v := (snoc encUnary).comp ((hl.comp par).prod (snd input encUnary))
  exact intBin_natCast.comp (hp.comp ((hx.comp par).prod (hf.comp (par.prod v))))

variable [Inhabited K] (hd : Data.Efficient src dst d)
  (hp : ComputableInPolyTime (fun a => project a.1 a.2) (encProd src dst) encNat)
include hd hp

theorem excess_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hh : ComputableInPolyTime h input encUnary)
    (hb : ComputableInPolyTime b input Code.encRaw) :
    ComputableInPolyTime
      (fun y => excess C (x y) (d (x y)) (project (x y)) (n y) (h y) (b y)) input encIntBin := by
  have par := fst input (encList encUnary)
  have root := hb.snd'.snd'.fst'.comp par
  have u := hb.snd'.snd'.snd'
  have word := snd input (encList encUnary)
  apply hb.fst'.ite
  · apply intBin_neg.comp
    apply delta_poly hp hx _ (unary_add' hn (const 1)) u
    exact hd.column_poly C (hx.comp par) (hn.comp par) root word
  · apply delta_poly hp hx _ hh u
    exact hd.row_poly C (hx.comp par) (hn.comp par) (hh.comp par) root word

theorem score_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hh : ComputableInPolyTime h input encUnary)
    (hl : ComputableInPolyTime l input (encList encUnary)) :
    ComputableInPolyTime
      (fun y => score C (x y) (d (x y)) (project (x y)) (n y) (h y) (l y)) input encIntBin := by
  have p := Code.parse_poly hn hl
  have a := excess_poly C hd hp hx hn hh p
  have count := binary_div' (intBin_natAbs.comp a) (binary_factorial.comp hn)
  have index := unary_to_binary.comp p.snd'.fst'
  exact (Code.legal_poly hn hh hl).ite
    (ite_decide (binary_lt' index count) (intBin_sign.comp a) (const 0)) (const 0)

theorem signed_poly {w : Y → List Bool} (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hh : ComputableInPolyTime h input encUnary)
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime
      (fun y => signed C (x y) (d (x y)) (project (x y)) (n y) (h y) (w y)) input encIntBin :=
  score_poly C hd hp hx hn hh (Fields.read_poly (fieldCount_poly hn) (base_poly hn hh) hw)

end GraphCounting.Wilf.LocalDivision.Unrestricted
