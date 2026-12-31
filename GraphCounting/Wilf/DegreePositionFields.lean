module

public import GraphCounting.Wilf.DegreeReflectionTime
public import GraphCounting.Wilf.DegreeReserveBits
public import GraphCounting.Wilf.FiniteGraphs
import Mathlib.Data.List.GetD

/-! # The two square-width fields of a floor position

The first field stores all entries of the adjacency matrix, including
the diagonal. The second stores the index in little-endian order.
Both readers preserve every bit on words of the prescribed width.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open Reflection.Machine LocalDivision

def matrixField (n : ℕ) (w : List Bool) : Board :=
  make n fun i j => w.getD (j + n * i) false

theorem matrixField_blocks {n : ℕ} (w : Word (n*n)) :
    matrixField n (List.ofFn w) = List.ofFn fun i : Fin n => List.ofFn (block w i) := by
  apply range_map
  intro i
  apply range_map
  intro j
  change (List.ofFn w).getD (finProdFinEquiv (i, j)).val false = w (finProdFinEquiv (i, j))
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Fin.isLt _),
    List.getElem_ofFn]

theorem matrixField_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    matrixField n (List.ofFn (FiniteGraphs.matrix G)) = board G := by
  rw [matrixField_blocks, FiniteGraphs.matrix, block_blocksEquiv_symm]
  rfl

theorem matrixField_inj (n : ℕ) :
    Function.Injective (fun w : Word (n*n) => matrixField n (List.ofFn w)) := by
  intro u v h
  simp only [matrixField_blocks] at h
  apply blocksEquiv.injective
  funext i
  exact List.ofFn_injective (congrFun (List.ofFn_injective h) i)

def indexField (w : List Bool) : ℕ := binaryValue w.reverse

theorem indexField_eq (n : ℕ) (v : Fin (2^(n*n))) :
    indexField (List.ofFn ((equivFin (n*n)).symm v)) = v.val := by
  rw [indexField, binaryValue_reverse_ofFn, Equiv.apply_symm_apply]

theorem indexField_inj (n : ℕ) :
    Function.Injective (fun w : Word (n*n) => indexField (List.ofFn w)) := by
  intro u v h
  apply (equivFin (n*n)).injective
  exact Fin.ext (by simpa only [indexField, binaryValue_reverse_ofFn] using h)

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}

theorem matrixField_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => matrixField (n x) (w x)) src encBoard := by
  unfold matrixField
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have offset := unary_mul' (hn.comp p.fst') p.snd'
  exact listGetDWithInput ((bitsToList.comp hw).comp p.fst')
    (unary_add' (snd _ encUnary) offset) false

theorem indexField_time (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => indexField (w x)) src encNat := by
  apply (bitsToNat.comp hw).of_enc_eq
  intro x
  rw [indexField, ← ofBits_reverse, List.reverse_reverse]
  rfl

end GraphCounting.Wilf.Degrees.Reserve.Machine
