module

public import GraphCounting.Wilf.DegreeTypeHeader

/-! # The multiplicity word of the identity permutation

The field for cycles of length one holds n. Each other field is zero.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Cslib.BitString Membership.PartitionWord Turing.MultiTapeTM ComputableInPolyTime

def identityBits (n : ℕ) : List Bool :=
  (List.range n).flatMap fun i => lowBits n.size (if i = 0 then n else 0)

theorem identityBits_eq (n : ℕ) :
    identityBits n = Consecutive.typeWord (Layout.oneShape n) := by
  rw [identityBits,List.flatMap_def,Consecutive.typeWord,encode,fields,
    Equiv.symm_trans_apply,ofFn_blocksEquiv_symm]
  apply congrArg List.flatten
  apply Reflection.Machine.range_map
  intro i
  rw [Equiv.piCongrRight_symm_apply,Pi.map_apply,← lowBits_eq_ofFn_equivFin_symm]
  simp [Layout.oneShape,fullType_eq,Multiset.count_replicate]

theorem identityBits_time : ComputableInPolyTime identityBits encUnary encBits := by
  apply flatMapToBitsWithInput range
  have n := unary_to_binary.comp (fst encUnary encUnary)
  exact bitsLow (binary_size.comp n)
    (ite_decide (unary_beq (snd encUnary encUnary) (const 0)) n (const 0))

end GraphCounting.Wilf.Degrees.Reserve.Machine
