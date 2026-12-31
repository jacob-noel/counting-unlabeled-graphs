module

public import GraphCounting.Wilf.DegreeTypeCopies
public import GraphCounting.Wilf.DegreeCopyHeader

/-! # The five descriptions of a signed copy

The first three entries are the stage, the header and the binary
pattern rank. The remaining entries are the copy index and two lists
of small integers. The last list is the current prefix, except in the
pattern join where the depth and the rank together specify it.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev Label := ℕ × List Bool × ℕ × ℕ × List ℕ × List ℕ
abbrev encLabel := encProd encNat (encProd encBits (encProd encNat
  (encProd encUnary (encProd (encList encUnary) (encList encUnary)))))

def gridLabel {n : ℕ} (i : ℕ) (t : Table.Sides n × ℕ × List ℕ) : Label :=
  (0,headBits t.1,t.2.1,i,[],t.2.2)

def patternLabel {n q : ℕ} (i : ℕ) (t : Table.EmptyAt n q × ℕ × ℕ) : Label :=
  (1,headBits t.1.1,t.2.2,i,gridIndices t.1.2,[t.2.1])

def rowLabel {n : ℕ} (i : ℕ) (t : Table.Sides n × List ℕ × List ℕ) : Label :=
  (2,headBits t.1,0,i,t.2)

def cycleLabel {n : ℕ} (i : ℕ) (t : Shape n × List ℕ × List ℕ) : Label :=
  (3,headBits (CycleJoin.blank t.1),0,i,t.2)

def typeLabel (n i : ℕ) (t : List ℕ × List ℕ) : Label :=
  (4,nullHead n,0,i,t)

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

def stamp (i : ℕ) : p.network.Node → Label :=
  Sum.elim (fun v => gridLabel i (GridSplit.key p v))
    (Sum.elim (fun v => patternLabel i (PatternJoin.key (bits := bits) (k := k) v))
      (Sum.elim (fun v => rowLabel i (RowSplit.key p v))
        (Sum.elim (fun v => cycleLabel i (CycleJoin.key p v))
          (fun v => typeLabel bits.length i (TypeJoin.key p v)))))

def label (c : p.network.Copy) : Label := stamp p c.2.val c.1

private theorem patternLabel_inj {n q : ℕ} [NeZero q] (i : ℕ) :
    Function.Injective (patternLabel (n := n) (q := q) i) := by
  rintro ⟨⟨b,x⟩,a,r⟩ ⟨⟨c,y⟩,j,s⟩ eq
  simp only [patternLabel,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at eq
  obtain ⟨root,rank,grid,depth⟩ := eq
  have same : b = c := headBits_injective root
  subst c
  rw [gridIndices_injective b grid,rank,depth]

theorem stamp_injective (i : ℕ) : Function.Injective (stamp p i) := by
  intro v w eq
  rcases v with v|v|v|v|v <;> rcases w with w|w|w|w|w <;>
    try
      have h := congrArg Prod.fst eq
      dsimp only [stamp,Sum.elim,gridLabel,patternLabel,rowLabel,cycleLabel,typeLabel] at h
      exact False.elim (absurd h (by decide))
  · apply congrArg (GridSplit.node p)
    apply GridSplit.key_injective p
    exact Prod.ext (headBits_injective (congrArg (fun t => t.2.1) eq))
      (Prod.ext (congrArg (fun t => t.2.2.1) eq) (congrArg (fun t => t.2.2.2.2.2) eq))
  · apply congrArg (PatternJoin.preparedNode p)
    apply PatternJoin.key_injective
    exact patternLabel_inj i eq
  · apply congrArg (RowSplit.node p)
    apply RowSplit.key_injective p
    exact Prod.ext (headBits_injective (congrArg (fun t => t.2.1) eq))
      (congrArg (fun t => t.2.2.2.2) eq)
  · apply congrArg (CycleJoin.node p)
    apply CycleJoin.key_injective p
    exact Prod.ext (congrArg Sigma.fst (headBits_injective (congrArg (fun t => t.2.1) eq)))
      (congrArg (fun t => t.2.2.2.2) eq)
  · exact congrArg (TypeJoin.node p) (TypeJoin.key_injective p (congrArg (fun t => t.2.2.2.2) eq))

theorem stamp_index (i : ℕ) (v : p.network.Node) : (stamp p i v).2.2.2.1 = i := by
  rcases v with v|v|v|v|v <;> rfl

theorem label_injective : Function.Injective (label p) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ eq
  have index : i.val = j.val := (stamp_index p i.val v).symm.trans
    ((congrArg (fun t => t.2.2.2.1) eq).trans (stamp_index p j.val w))
  change stamp p i.val v = stamp p j.val w at eq
  rw [index] at eq
  obtain rfl := stamp_injective p j.val eq
  rw [Fin.ext index]

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
