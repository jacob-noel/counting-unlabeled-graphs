module

public import GraphCounting.Wilf.DegreeCopyFields
public import GraphCounting.Wilf.DegreePosition
public import GraphCounting.Wilf.LocalDivisionFields

/-! # The binary fields of a signed copy

The stage occupies three bits. The type and side header is padded to
n grid fields, followed by the binary pattern rank and the remaining
grid fields. The rank and stage are read without saturation. Saturation
of a grid field at q leaves it outside the range of every fitting record.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open LocalDivision Insertion.Strip Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Raw := ℕ × List Bool × ℕ × List ℕ
abbrev encRaw := encProd encNat (encProd encBits (encProd encNat (encList encUnary)))

def RawFits (n q r : ℕ) (a : Raw) : Prop :=
  a.1 < 5 ∧ a.2.1.length = headerWidth n ∧ a.2.2.1.size ≤ r ∧
    a.2.2.2.length = 3*n+5 ∧ ∀ j ∈ a.2.2.2, j < q

def padding (n q : ℕ) := Fields.width n q - headerWidth n

def readRaw (n q r : ℕ) (w : List Bool) : Raw :=
  let h := w.drop 3
  let t := (h.drop (headerWidth n)).drop (padding n q)
  (indexField (w.take 3), h.take (headerWidth n), indexField (t.take r),
    Fields.read (3*n+5) q (t.drop r))

/-- The padding is the only part omitted by the reader. A later test
checks that the decoded fields describe an actual copy. -/
def validRaw (n q _r : ℕ) (w : List Bool) : Bool :=
  decide ((((w.drop 3).drop (headerWidth n)).take (padding n q)) =
    List.replicate (padding n q) false)

section Time

variable {X : Type} {src : X ↪ List Bool} {n q r : X → ℕ} {w : X → List Bool}

private theorem padding_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) :
    ComputableInPolyTime (fun x => padding (n x) (q x)) src encUnary :=
  unary_sub' (Fields.width_poly hn hq) (headerWidth_time.comp hn)

theorem readRaw_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (hr : ComputableInPolyTime r src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => readRaw (n x) (q x) (r x) (w x)) src encRaw := by
  have h := bitsDropWithInput hw (const 3)
  have width := headerWidth_time.comp hn
  have t := bitsDropWithInput (bitsDropWithInput h width) (padding_time hn hq)
  have count := unary_add' (unary_mul' (const 3) hn) (const 5)
  exact (indexField_time (bitsTakeWithInput hw (const 3))).prod
    ((bitsTakeWithInput h width).prod ((indexField_time (bitsTakeWithInput t hr)).prod
      (Fields.read_poly count hq (bitsDropWithInput t hr))))

theorem validRaw_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (_hr : ComputableInPolyTime r src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => validRaw (n x) (q x) (r x) (w x)) src encBool := by
  have t := bitsDropWithInput (bitsDropWithInput hw (const 3)) (headerWidth_time.comp hn)
  have p := padding_time hn hq
  exact decide_eq' (bitsTakeWithInput t p) ((bitsReplicate false).comp p)

end Time

variable {n q r : ℕ} {a : Raw}

abbrev fieldWidth (n q r : ℕ) :=
  3 + (headerWidth n + (padding n q + (r + Fields.width (3*n+5) q)))

theorem fieldWidth_eq (hq : 2*n < q) :
    fieldWidth n q r = Table.overhead n q + r := by
  have room : headerWidth n ≤ Fields.width n q := by
    by_cases zero : n = 0
    · simp [zero,headerWidth,Membership.PartitionWord.width,Fields.width]
    have step : n.size + 1 ≤ q.size := by
      rw [← Nat.size_shiftLeft zero 1,Nat.shiftLeft_eq]
      exact Nat.size_le_size (by omega)
    simpa only [headerWidth,Membership.PartitionWord.width,Fields.width,Nat.mul_add,Nat.mul_one]
      using Nat.mul_le_mul_left n step
  rw [fieldWidth,padding,← Nat.add_assoc (headerWidth n),Nat.add_sub_of_le room]
  unfold Fields.width Table.overhead
  ring

def joinFields (s : Word 3) (h : Word (headerWidth n)) (p : Word (padding n q))
    (i : Word r) (f : Word (Fields.width (3*n+5) q)) : Word (fieldWidth n q r) :=
  Fin.append s (Fin.append h (Fin.append p (Fin.append i f)))

private theorem read_join (s : Word 3) (h : Word (headerWidth n)) (p : Word (padding n q))
    (i : Word r) (f : Word (Fields.width (3*n+5) q)) :
    readRaw n q r (List.ofFn (joinFields s h p i f)) =
      ((equivFin 3 s).val, List.ofFn h, (equivFin r i).val,
        Fields.read (3*n+5) q (List.ofFn f)) := by
  simp only [readRaw,joinFields,List.ofFn_fin_append,List.drop_left' List.length_ofFn,
    List.take_left' List.length_ofFn,indexField,binaryValue_reverse_ofFn]

private theorem valid_join (s : Word 3) (h : Word (headerWidth n)) (p : Word (padding n q))
    (i : Word r) (f : Word (Fields.width (3*n+5) q)) :
    validRaw n q r (List.ofFn (joinFields s h p i f)) = true ↔ p = fun _ => false := by
  simp only [validRaw,joinFields,List.ofFn_fin_append,List.drop_left' List.length_ofFn,
    List.take_left' List.length_ofFn,decide_eq_true_eq,← List.ofFn_const,List.ofFn_injective.eq_iff]

def smallRecord (ha : RawFits n q r a) : Fields.Record (3*n+5) q :=
  ⟨a.2.2.2,ha.2.2.2.1,ha.2.2.2.2⟩

def assembleRaw (ha : RawFits n q r a) : Word (fieldWidth n q r) :=
  joinFields ((equivFin 3).symm ⟨a.1,ha.1.trans (by decide)⟩)
    (fun j => a.2.1.get (Fin.cast ha.2.1.symm j)) (fun _ => false)
    ((equivFin r).symm ⟨a.2.2.1,Nat.size_le.mp ha.2.2.1⟩) (smallRecord ha).pack

def packRaw (hq : 2*n < q) (ha : RawFits n q r a) : Word (Table.overhead n q + r) :=
  fun i => assembleRaw ha (Fin.cast (fieldWidth_eq hq).symm i)

private theorem written_pack (hq : 2*n < q) (ha : RawFits n q r a) :
    List.ofFn (packRaw hq ha) = List.ofFn (assembleRaw ha) :=
  (List.ofFn_congr (fieldWidth_eq hq) (assembleRaw ha)).symm

theorem readRaw_eq (hq : 2*n < q) (ha : RawFits n q r a) :
    readRaw n q r (List.ofFn (packRaw hq ha)) = a := by
  rw [written_pack,assembleRaw,read_join,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,← List.ofFn_congr ha.2.1 a.2.1.get,
    List.ofFn_get,Fields.Record.read_pack]
  rfl

theorem validRaw_pack (hq : 2*n < q) (ha : RawFits n q r a) :
    validRaw n q r (List.ofFn (packRaw hq ha)) = true := by
  rw [written_pack,assembleRaw,valid_join]

private theorem split_word (w : Word (fieldWidth n q r)) :
    ∃ (s : Word 3) (h : Word (headerWidth n)) (p : Word (padding n q))
      (i : Word r) (f : Word (Fields.width (3*n+5) q)), w = joinFields s h p i f := by
  obtain ⟨⟨s,t⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) 3 _).surjective w
  obtain ⟨⟨h,u⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (headerWidth n) _).surjective t
  obtain ⟨⟨p,v⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (padding n q) _).surjective u
  obtain ⟨⟨i,f⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) r _).surjective v
  exact ⟨s,h,p,i,f,rfl⟩

theorem packRaw_unique (hq : 2*n < q) (ha : RawFits n q r a) (w : Word (Table.overhead n q + r))
    (ok : validRaw n q r (List.ofFn w) = true) (eq : readRaw n q r (List.ofFn w) = a) :
    w = packRaw hq ha := by
  obtain ⟨s,h,p,i,f,parts⟩ := split_word (n := n) (q := q) (r := r)
    (fun j => w (Fin.cast (fieldWidth_eq hq) j))
  have written := (List.ofFn_congr (fieldWidth_eq hq).symm w).trans (congrArg List.ofFn parts)
  rw [written,valid_join] at ok
  replace eq := eq.trans (readRaw_eq hq ha).symm
  rw [written,read_join,written_pack,assembleRaw,read_join,Fields.Record.read_pack] at eq
  obtain ⟨stage,tail⟩ := Prod.mk.inj eq
  obtain ⟨head,tail⟩ := Prod.mk.inj tail
  obtain ⟨rank,fields⟩ := Prod.mk.inj tail
  apply List.ofFn_injective
  rw [written,written_pack,assembleRaw,
    (equivFin 3).injective (Fin.ext stage),List.ofFn_injective head,ok,
    (equivFin r).injective (Fin.ext rank),((smallRecord ha).pack_read f).mp fields]

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
