module

public import GraphCounting.Wilf.FourierProjection

/-! # The scalar operations on the factorial grid

A scalar uses the cyclotomic coordinates from §10.3. Accessing its
first coordinate performs the projection on a finished edge.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Fourier Fourier.Machine LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

abbrev scalarGrid (m : ℕ) := factorialGrid (large m)

def scalarNormal (m : ℕ) :=
  baseCodec.nat m (BinaryGcd.modInv (Fourier.Machine.H m) (N m).factorial)

def scalarPoint (m j : ℕ) := (cyclotomic factorial_time grid_time).generator m j

theorem scalarNormal_eq (m : ℕ) :
    scalarNormal m = baseCodec.encode m (scalarGrid m).normal := by
  have eq := BinaryGcd.natCast_modInv_eq_inv (Nat.factorial_pos (N m))
    ((grid_prime m).out.coprime_factorial_of_lt (large m))
  let f : ZMod (N m).factorial →+* Scalar m := AdjoinRoot.of _
  rw [scalarNormal,baseCodec.nat_eq,← map_natCast f,eq]
  rfl

theorem scalarPoint_eq (m j : ℕ) :
    scalarPoint m j = baseCodec.encode m ((scalarGrid m).point (j : ZMod (Fourier.Machine.H m))) := by
  rw [scalarPoint, Codec.Relation.generator_eq]
  change baseCodec.encode m (root _ _ ^ j) =
    baseCodec.encode m (root _ _ ^ (j : ZMod (Fourier.Machine.H m)).val)
  rw [ZMod.val_natCast,periodic]

theorem scalarProject_eq (m : ℕ) (a : Scalar m) :
    (baseCodec.encode m a).getD 0 0 = (project (N m).factorial (Fourier.Machine.H m) a).val := by
  let R := cyclotomic factorial_time grid_time
  exact R.read a (R.pos m) 0

variable {X : Type} {src : X ↪ List Bool} {m j : X → ℕ}

theorem scalarNormal_time (hm : ComputableInPolyTime m src encUnary) :
    ComputableInPolyTime (fun x => scalarNormal (m x)) src (encList encNat) :=
  baseCodec.nat_poly hm (binary_modInv' (unary_to_binary.comp (grid_time.comp hm))
    (factorial_time.comp hm))

theorem scalarPoint_time (hm : ComputableInPolyTime m src encUnary)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => scalarPoint (m x) (j x)) src (encList encNat) :=
  (cyclotomic factorial_time grid_time).generator_poly.comp (hm.prod hj)

end GraphCounting.Wilf.Degrees.Reserve.Machine
