module

public import GraphCounting.Wilf.DegreePatternForm
public import GraphCounting.Wilf.DegreeColumnLegal
public import GraphCounting.Wilf.DegreeColumnProduct
public import GraphCounting.Wilf.DegreeOutsideProduct
public import GraphCounting.Wilf.DegreePackedCountTime

/-! # The executable pattern count of Lemma 11.1

Check the syntax before evaluating the product. The count is zero
both for a malformed word and for a legal prefix whose completions
all have too many marks. The split and the join use this same count.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def packedProduct (n a : ℕ) (h : Header) (u : List ℕ) : ℕ :=
  let cols := columnKeys n a h
  let outs := outsideKeys n a h
  let z := packedBase n
  columnProduct n a h cols z u *
    outsideProduct n h outs z (u.drop (cols.length * (a+1)))

def countPrefix (n a k : ℕ) (h : Header) (u : List ℕ) : ℕ :=
  if legalParts (columnLegal a) n a (columnKeys n a h).length (outsideKeys n a h).length u
  then unpackCount n k (packedProduct n a h u)
  else 0

section Correctness

open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a)

theorem packedProduct_eq (P : Pattern b.2 a) (u : List ℕ)
    (ok : agreesUpTo (numericWord b ha P) u) :
    (packedProduct n a (header b) u : ℤ) =
      (wordCut ha P u.length).countProduct ⟨0,ha⟩ (packedBase n : ℤ) := by
  obtain ⟨cols,bits,_⟩ := (word_parts_iff b ha P u).mp ok
  simp only [packedProduct,Nat.cast_mul,(keys_lengths b ha).1]
  exact congrArg₂ (· * ·) (columnProduct_eq b ha P _ u cols)
    (outsideProduct_eq b ha P u.length _ _ List.length_drop bits)

theorem countPrefix_eq (k : ℕ) :
    countPrefix n a k (header b) = prefixCountAt b ha k := by
  funext u
  have syntaxOK := legalParts_iff b ha (columnLegal a) (columnLegal_iff ha) u
  unfold countPrefix
  split
  next legal =>
    obtain ⟨P,hP⟩ := syntaxOK.mp legal
    have len : u.length ≤ 2*n.choose 2+1 := by
      have eq := congrArg List.length hP
      rw [List.length_take,numericWord_length] at eq
      exact eq.symm.trans_le (min_le_right _ _)
    have eq := congrArg Int.toNat (packedProduct_eq b ha P u hP)
    rw [Int.toNat_natCast] at eq
    rw [eq,Prefix.count_packed,← prefixCountAt_eq b ha k P _ len,hP]
  next bad =>
    exact (prefixCountAt_zero b ha k u (mt syntaxOK.mpr bad)).symm

end Correctness

end GraphCounting.Wilf.Degrees.Reserve.Machine
