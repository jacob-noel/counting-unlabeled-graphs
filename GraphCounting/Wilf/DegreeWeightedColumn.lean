module

public import GraphCounting.Wilf.DegreeColumnProduct
public import GraphCounting.Wilf.FourierMachine

/-! # A column in the weighted pattern join

A row with no observed mark contributes both edge weights. A known mark
selects one weight according to the side of the block. A star needs one
product for each possible location of its single mark.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Fourier.Machine

namespace WeightedColumn

def cell (m : ℕ) (side : Bool) (w : Bool → List ℕ) : Option Bool → List ℕ
  | none => baseCodec.add m (w false) (w true)
  | some mark => w (decide (side ≠ mark))

def rows (m a : ℕ) (side : Bool) (w : ℕ → Bool → List ℕ) (marks : ℕ → Option Bool) :=
  baseCodec.prod m ((List.range a).map fun r => cell m side (w r) (marks r))

def value (m a : ℕ) (side : Bool) (w : ℕ → Bool → List ℕ) (u : List ℕ) :=
  if u.length = 0 then rows m a side w (fun _ => none)
  else if u.getD 0 0 = 2 then rows m a side w (fun _ => some false)
  else if u.getD 0 0 = 3 then
    baseCodec.sum m ((List.range a).map fun i =>
      rows m a side w (fun r => some (decide (r = i))))
  else rows m a side w (pairState a u)

section Correctness

open scoped Classical

variable {m a : ℕ} (b : Bool) (w : ℕ → Bool → List ℕ) (W : Fin a → Prop → Scalar m)
    (hw : ∀ (i : Fin a) (e : Bool), w i.val e = baseCodec.encode m (W i (e = true)))

private theorem rows_eq (marks : ℕ → Option Bool) (f : Fin a → Scalar m)
    (ok : ∀ r : Fin a, cell m b (w r.val) (marks r.val) = baseCodec.encode m (f r)) :
    rows m a b w marks = baseCodec.encode m (∏ r, f r) := by
  rw [rows,← List.prod_ofFn,← baseCodec.prod_eq,List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range,List.map_map,List.map_map]
  exact congrArg (baseCodec.prod m) (List.map_congr_left fun i _ => ok i)

include hw

private theorem cell_eq (r : Fin a) (mark : Option Bool) :
    cell m b (w r.val) mark = baseCodec.encode m
      (factor (fun e => ∀ t, mark = some t → ((e ↔ b = false) ↔ t = true)) (W r)) := by
  cases b <;> rcases mark with _ | (_ | _) <;>
    simp [cell,hw,factor,baseCodec.add_eq]

private theorem star_eq :
    baseCodec.sum m ((List.range a).map fun i => rows m a b w (fun r => some (decide (r = i)))) =
      baseCodec.encode m (columnValue b .star W) := by
  rw [columnValue,← List.sum_ofFn,← baseCodec.sum_eq,List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range,List.map_map,List.map_map]
  apply congrArg (baseCodec.sum m)
  apply List.map_congr_left
  intro i _
  apply rows_eq
  intro r
  cases b <;> by_cases eq : r = i <;> simp [cell,hw,Fin.val_inj,single,eq]

private theorem pair_eq (s : Symbol a) (k : ℕ) {i j : Fin a} (lt : i < j)
    (hs : head s = some (some (i,j))) :
    rows m a b w (pairState a ((columnDigits s).take (k+1))) =
      baseCodec.encode m (columnValue b (.pair (observedPair s k lt)) W) := by
  apply rows_eq
  intro r
  rw [pairState_eq s k lt hs]
  exact cell_eq b w W hw r _

theorem value_eq (s : Symbol a) (k : ℕ) :
    value m a b w ((columnDigits s).take k) =
      baseCodec.encode m (columnValue b (headPrefix s k) W) := by
  cases k with
  | zero =>
    simp only [headPrefix,List.take_zero,value,List.length_nil,ite_true]
    apply rows_eq
    intro r
    simp [cell,hw,factor,baseCodec.add_eq]
  | succ k =>
    cases s with
    | none =>
      simpa [value,columnDigits_eq,headPrefix,head,letterCode] using star_eq b w W hw
    | some t =>
      by_cases large : 2 ≤ t.val.card
      · have eq : head (some t) = some (some ((firstPair t.val large).choose,
            (firstPair t.val large).choose_spec.choose)) := by rw [head,dite_eq_left large]
        have two (x : ℕ) : 4+x ≠ 2 := by omega
        have three (x : ℕ) : 4+x ≠ 3 := by omega
        simpa [value,columnDigits_eq,headPrefix,large,eq,letterCode,two,three] using
          pair_eq b w W hw (some t) k (firstPair t.val large).choose_spec.choose_spec.1 eq
      · simp only [value,columnDigits_eq,headPrefix,head,dite_eq_right large,letterCode,
          List.take_succ_cons,List.length_cons,Nat.succ_ne_zero,ite_false,List.getD_cons_zero,ite_true]
        apply rows_eq
        intro r
        cases b <;> simp [cell,hw,factor]

end Correctness

section Time

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {m a : X → ℕ} {u : X → List ℕ}
    {b : X → Bool} {w : X → ℕ → Bool → List ℕ}

theorem value_time (hm : ComputableInPolyTime m src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hb : ComputableInPolyTime b src encBool)
    (hw : ComputableInPolyTime (fun y : X × ℕ × Bool => w y.1 y.2.1 y.2.2)
      (encProd src (encProd encUnary encBool)) (encList encNat))
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => value (m x) (a x) (b x) (w x) (u x)) src (encList encNat) := by
  have p := fst src encUnary
  have r := snd src encUnary
  have free := baseCodec.add_poly (hm.comp p)
    (hw.comp (p.prod (r.prod (const false)))) (hw.comp (p.prod (r.prod (const true))))
  have head := listGetDWithInput hu (const 0) 0
  apply ite_decide (decide_eq' hu.length_list' (const 0))
  · exact baseCodec.prod_poly hm (mapWithInput (range.comp ha) free)
  apply ite_decide (decide_eq' head (const 2))
  · exact baseCodec.prod_poly hm (mapWithInput (range.comp ha)
      (hw.comp (p.prod (r.prod (decide_ne (hb.comp p) (const false))))))
  apply ite_decide (decide_eq' head (const 3))
  · apply baseCodec.sum_poly hm
    apply mapWithInput (range.comp ha)
    apply baseCodec.prod_poly (hm.comp p)
    apply mapWithInput (range.comp (ha.comp p))
    have q := fst (encProd src encUnary) encUnary
    have i := snd (encProd src encUnary) encUnary
    exact hw.comp (q.fst'.prod (i.prod (decide_ne (hb.comp q.fst') (unary_beq i q.snd'))))
  · apply baseCodec.prod_poly hm
    apply mapWithInput (range.comp ha)
    refine pairState_apply_time (f := fun y : X × ℕ => cell (m y.1) (b y.1) (w y.1 y.2))
      (ha.comp p) (hu.comp p) r free ?_
    have q := fst (encProd src encUnary) encBool
    exact hw.comp (q.fst'.prod (q.snd'.prod (decide_ne (hb.comp q.fst') (snd _ encBool))))

end Time

end WeightedColumn
end GraphCounting.Wilf.Degrees.Reserve.Machine
