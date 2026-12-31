module

public import GraphCounting.Wilf.DegreePositionMass
public import GraphCounting.Wilf.DegreePositionParse

/-! # A unique binary name for each floor position

The fields have lengths n times the bit length of n, n, n² and n².
They represent the cycle multiplicities, sides, standard realization
and index. Injectivity of the field decoders prevents additional copies
of a valid position from passing the test.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision Insertion Insertion.Strip Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

def positionValid (mass : Weight) (x : Prepared) (w : List Bool) : Bool :=
  positionHeader x.1.length w && within mass x (positionData x.1.length w)

theorem positionValid_time {mass : Weight} (hm : ComputableInPolyTime mass encWeightInput encNat) :
    ComputableInPolyTime (fun y : Prepared × List Bool => positionValid mass y.1 y.2)
      (encProd encPrepared encBits) encBool := by
  have x := fst encPrepared encBits
  have w := snd encPrepared encBits
  have n := length_bits.comp x.fst'
  exact bool_and' (positionHeader_time n w) (within_time hm x (positionData_time n w))

noncomputable section

variable {bits : List Bool} {k d : ℕ} (p : Ready bits k d)

def positionWord (z : p.network.Position) : Word (positionWidth bits.length) :=
  let G := startGraph (positive bits.length k) z.1
  let r : Fin (2^(bits.length * bits.length)) := ⟨z.2.val,position_bound p.bound z⟩
  Fin.append (headerWord z.1.1) (Fin.append (FiniteGraphs.matrix G) ((equivFin _).symm r))

theorem positionWord_header (z : p.network.Position) :
    positionHeader bits.length (List.ofFn (positionWord p z)) = true := by
  rw [positionWord,positionHeader_fields,validHeader_iff]
  exact ⟨z.1.1,rfl⟩

theorem positionWord_data (z : p.network.Position) :
    positionData bits.length (List.ofFn (positionWord p z)) = p.positionView z := by
  rw [positionWord,positionData_fields,decode_headerWord,matrixField_eq,indexField_eq]
  rfl

def positionCode : p.network.Position ↪ Word (positionWidth bits.length) where
  toFun := positionWord p
  inj' := by
    intro z z' eq
    apply p.positionView.injective
    rw [← positionWord_data,eq,positionWord_data]

theorem positionValid_iff {mass : Weight} (h : ComputesWeight mass bits k d)
    (w : Word (positionWidth bits.length)) :
    positionValid mass (bits,k,d) (List.ofFn w) = true ↔ w ∈ Set.range (positionCode p) := by
  rw [positionValid,Bool.and_eq_true]
  constructor
  · rintro ⟨head,ok⟩
    have found : ∃ z : p.network.Position,
        p.positionView z = positionData bits.length (List.ofFn w) := by
      obtain ⟨u,v,i,rfl⟩ := split_position w
      rw [positionHeader_fields,validHeader_iff] at head
      obtain ⟨b,rfl⟩ := head
      rw [positionData_fields,decode_headerWord] at ok ⊢
      exact h.exists_position p b _ _ ok
    obtain ⟨z,hz⟩ := found
    exact ⟨z,positionData_inj _ _ (positionWord_header p z) head
      ((positionWord_data p z).trans hz)⟩
  · rintro ⟨z,rfl⟩
    refine ⟨positionWord_header p z,?_⟩
    change within mass (bits,k,d) (positionData bits.length (List.ofFn (positionWord p z))) = true
    rw [positionWord_data]
    exact h.accepts p z

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
