module

public import GraphCounting.Wilf.DegreeWeightGraph
public import GraphCounting.Wilf.DegreeWeightType
public import GraphCounting.Wilf.DegreeWeightStripsTime
public import GraphCounting.Wilf.DegreeWeightValue

/-! # Computing the input of Table 11.1

Before the division by n! a position carries the class size times
the number of passing realizations. We check the cost and the
standard placement of every star before using that integer.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

def standard (n a k : ℕ) (h : Header) (G : Board) : Bool :=
  graphOK n k h G && firstRows n h G (rowBlocks n a h)

def inputWeight : Weight := fun ((bits,k,_),h,G) =>
  let n := bits.length
  let a := blockSize n k
  if standard n a k h G then typeMass n h * patternValue bits h G (rowBlocks n a h)
  else 0

theorem inputWeight_time : ComputableInPolyTime inputWeight encWeightInput encNat := by
  have x := fst encPrepared (encProd encHeader encBoard)
  have data := snd encPrepared (encProd encHeader encBoard)
  have n := length_bits.comp x.fst'
  have k := x.snd'.fst'
  have blocks := rowBlocks_time n (blockSize_poly n k) data.fst'
  have ok := bool_and' (graphOK_time n k data.fst' data.snd')
    (firstRows_time n data.fst' data.snd' blocks)
  have val := patternValue_time x.fst' data.fst' data.snd' blocks
  exact ok.ite (binary_mul' (typeMass_time n data.fst') val) (const 0)

noncomputable section

open scoped Classical

variable {n a k : ℕ}

theorem standard_start (ha : 0 < a) (j : Table.Start n a k) :
    standard n a k (header j.1) (board (startGraph ha j)) = true := by
  let R : Record j.1.2 a := ⟨j.2.val,fun _ _ => ⟨0,ha⟩⟩
  rw [standard,Bool.and_eq_true,graphOK_iff]
  refine ⟨⟨realize j.1.2 a R,rfl,?_⟩,(firstRows_iff j.1 R ha).mpr rfl⟩
  exact (cost_eq R.1 R.2).trans_le j.2.property

theorem standard_iff (ha : 0 < a) (b : Table.Sides n) (G : Board) :
    standard n a k (header b) G = true ↔
      ∃ j : Table.Start n a k, j.1 = b ∧ board (startGraph ha j) = G := by
  constructor
  · rw [standard,Bool.and_eq_true,graphOK_iff]
    rintro ⟨⟨F,rfl,cost⟩,first⟩
    obtain ⟨⟨P,f⟩,rfl⟩ := (realize b.2 a).surjective F
    have eq := (firstRows_iff b ⟨P,f⟩ ha).mp first
    rw [cost_eq] at cost
    refine ⟨⟨b,P,cost⟩,rfl,?_⟩
    change f = fun _ _ => ⟨0,ha⟩ at eq
    rw [eq]
    rfl
  · rintro ⟨j,rfl,rfl⟩
    exact standard_start ha j

theorem inputWeight_spec (bits : List Bool) (k d : ℕ) :
    ComputesWeight inputWeight bits k d where
  value j := by
    let ha := positive bits.length k
    let R : Record j.1.2 (blockSize bits.length k) := ⟨j.2.val,fun _ _ => ⟨0,ha⟩⟩
    simp only [inputWeight,standard_start ha j,ite_true,typeMass_eq]
    exact congrArg (Membership.M _ _ * ·) (patternValue_eq rfl j.1 R)
  support b G h := by
    apply (standard_iff (positive _ _) b G).mp
    by_contra bad
    simp [inputWeight,bad] at h

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
