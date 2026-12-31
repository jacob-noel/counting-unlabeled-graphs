module

public import GraphCounting.Wilf.DegreePosition
public import GraphCounting.Wilf.DegreeIdentityBits

/-! # From a reserved binary word to the actual position code and back

The type field of a reserved position always names the identity.
The input word and both numerical fields use the same little-endian
convention as their readers.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine LocalDivision Insertion.Strip Layout Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

def serializeIdentity (n : ℕ) (v : View) : List Bool :=
  (identityBits n ++ v.1.2) ++ (v.2.1.flatten ++ wordBits (n*n) v.2.2)

def writePosition (y : Prepared × List Bool) : List Bool :=
  serializeIdentity y.1.1.length (writeWord y.1 (indexField y.2))

def readPosition (y : Prepared × List Bool) : Bool × List Bool :=
  let out := readWord y.1 (positionData y.1.1.length y.2)
  (out.1,wordBits (reservedWidth y.1) out.2)

theorem writePosition_time :
    ComputableInPolyTime writePosition (encProd encPrepared encBits) encBits := by
  have x := fst encPrepared encBits
  have n := length_bits.comp x.fst'
  have v := writeWord_time x (indexField_time (snd _ encBits))
  have head := bitsAppend (identityBits_time.comp n) v.fst'.snd'
  have matrix := listToBits.comp ((flatten encBool).comp v.snd'.fst')
  exact bitsAppend head (bitsAppend matrix (wordBits_time (unary_mul' n n) v.snd'.snd'))

theorem readPosition_time :
    ComputableInPolyTime readPosition (encProd encPrepared encBits) (encProd encBool encBits) := by
  have x := fst encPrepared encBits
  have data := positionData_time (length_bits.comp x.fst') (snd _ encBits)
  have out := readWord_time x data
  exact out.fst'.prod (wordBits_time (reservedWidth_time.comp x) out.snd')

noncomputable section

variable {bits : List Bool} {k d : ℕ} (p : Ready bits k d)

private theorem identity_type (n d : ℕ) : (expected n d).1 = oneShape n := by
  have shape {σ : Equiv.Perm (Fin n)} (t : Unrestricted.Shape n)
      (rep : Table.rep t = σ) (b : Cycles σ → Bool) : (packSides t rep b).1 = t := by
    subst σ
    rfl
  exact shape _ _ _

private theorem matrix_flat {n : ℕ} (G : SimpleGraph (Fin n)) :
    (board G).flatten = List.ofFn (FiniteGraphs.matrix G) := by
  rw [FiniteGraphs.matrix,ofFn_blocksEquiv_symm]
  rfl

private theorem serialize_eq (z : p.network.Position)
    (good : header z.1.1 = identityHeader bits.length d) :
    serializeIdentity bits.length (p.positionView z) = List.ofFn (positionCode p z) := by
  have e := header_inj (good.trans (header_expected bits.length d).symm)
  have shape : z.1.1.1 = oneShape bits.length :=
    (congrArg Sigma.fst e).trans (identity_type _ _)
  have head : identityBits bits.length = Consecutive.typeWord z.1.1.1 := by
    erw [shape,identityBits_eq]
  let j : Fin (2^(bits.length*bits.length)) := ⟨z.2.val,position_bound p.bound z⟩
  have index : wordBits (bits.length*bits.length) z.2.val =
      List.ofFn ((equivFin _).symm j) := by
    simpa only [Equiv.apply_symm_apply] using wordBits_eq ((equivFin _).symm j)
  change (identityBits bits.length ++ (header z.1.1).2) ++
    ((board (startGraph (positive _ _) z.1)).flatten ++ wordBits _ z.2.val) =
      List.ofFn (positionWord p z)
  rw [head,index,matrix_flat,positionWord,headerWord]
  simp only [List.ofFn_fin_append]
  rfl

/-- The word-level version of Lemma 12.1 on the network actually used
by the verifier. The witness in the last line is the original bit string. -/
theorem reservation_codes :
    ∃ e : Word (reservedWidth (bits,k,d)) ↪ p.network.Position,
      (∀ w, writePosition ((bits,k,d),List.ofFn w) = List.ofFn (positionCode p (e w))) ∧
      (∀ z, (readPosition ((bits,k,d),List.ofFn (positionCode p z))).1 = true ↔
        z ∈ Set.range e) ∧
      (∀ w, readPosition ((bits,k,d),List.ofFn (positionCode p (e w))) = (true,List.ofFn w)) := by
  obtain ⟨e,image,recover,write⟩ := p.reservation
  refine ⟨e,?_,?_,?_⟩
  · intro w
    simp only [writePosition,indexField,binaryValue_reverse_ofFn,write]
    apply serialize_eq
    exact congrArg Prod.fst (write w).symm
  · intro z
    dsimp only [readPosition,positionCode]
    erw [positionWord_data p z]
    exact image z
  · intro w
    dsimp only [readPosition,positionCode]
    erw [positionWord_data p (e w),recover w]
    exact congrArg (fun l => (true,l)) (wordBits_eq w)

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
