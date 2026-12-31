import BoundedWitness
import MaskBoard

/-! # Boolean matrices in the bounded-degree verifier

Read the witness using the row order of the block encoding. Each edge
requires two matching one bits off the diagonal. After canonization,
flattening the board gives the entire word to compare with the witness.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.BitString FiniteGraphs
open GraphCounting.Wilf.Degrees.Reflection.Machine

def inputBoard (n : ℕ) (w : List Bool) : Board :=
  make n fun i j =>
    decide (i ≠ j) && (w.getD (j+n*i) false && w.getD (i+n*j) false)

def matrixBits (B : Board) : List Bool := B.flatten

def passes (bits : List Bool) (B : Board) : Bool :=
  (List.range bits.length).all fun i => bits.getD (degree bits.length B i) false

theorem inputBoard_eq (n : ℕ) (w : List Bool) :
    inputBoard n w = board (Bounded.read n (ofList (n*n) w)) := by
  classical
  apply make_eq
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  change _ ↔ i ≠ j ∧ block (ofList (n*n) w) i j = true ∧ block (ofList (n*n) w) j i = true
  simp only [Ne,Fin.val_inj,block_apply,ofList,finProdFinEquiv_apply_val]

theorem matrixBits_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    matrixBits (board G) = List.ofFn (matrix G) := by
  rw [matrix,ofFn_blocksEquiv_symm]
  rfl

private theorem allowed_iff (bits : List Bool) (d : ℕ) :
    bits.getD d false = true ↔ d ∈ allowedSet bits := by
  by_cases lt : d < bits.length
  · simp [allowedSet,lt]
  · simp [allowedSet,lt,List.getD_eq_getElem?_getD]

theorem passes_iff (bits : List Bool) (G : SimpleGraph (Fin bits.length)) :
    passes bits (board G) = true ↔ Passes (· ∈ allowedSet bits) G := by
  rw [passes,List.all_eq_true]
  constructor
  · intro ok i
    have h := ok i.val (List.mem_range.mpr i.isLt)
    rwa [allowed_iff,degree_eq G i] at h
  · intro ok i hi
    rw [allowed_iff,degree_eq G ⟨i,List.mem_range.mp hi⟩]
    exact ok _

variable {X : Type} {src : X ↪ List Bool}
  {n : X → ℕ} {w bits : X → List Bool} {B : X → Board}

theorem inputBoard_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src (encList encBool)) :
    ComputableInPolyTime (fun x => inputBoard (n x) (w x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  have len := hn.comp p.fst'
  have word := hw.comp p.fst'
  exact bool_and' (decide_ne i j) (bool_and'
    (listGetDWithInput word (unary_add' j (unary_mul' len i)) false)
    (listGetDWithInput word (unary_add' i (unary_mul' len j)) false))

theorem matrixBits_time (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => matrixBits (B x)) src (encList encBool) :=
  (flatten encBool).comp hB

theorem passes_time (hb : ComputableInPolyTime bits src (encList encBool))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => passes (bits x) (B x)) src encBool := by
  apply allWithInput (range.comp hb.length_list')
  have p := fst src encUnary
  have d := degree_time (hb.length_list'.comp p) (hB.comp p) (snd src encUnary)
  exact listGetDWithInput (hb.comp p) d false

end GraphCounting.Wilf.Degrees.Bounded.Machine

#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.inputBoard_eq
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.matrixBits_eq
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.passes_iff
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.inputBoard_time
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.matrixBits_time
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.passes_time
