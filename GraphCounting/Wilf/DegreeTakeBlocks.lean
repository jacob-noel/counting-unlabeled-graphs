module

public import Mathlib.Data.List.Basic

/-! # Prefixes of equal-width blocks

After subtracting the offset of a block, taking the remaining depth
keeps a whole block, a partial block or the empty word. This gives
one independent prefix condition for each index.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip

theorem take_blocks_iff {ι α : Type} [DecidableEq ι] {m : ℕ}
    (L : List ι) (nd : L.Nodup) (f g : ι → List α)
    (hf : ∀ i, (f i).length = m) (hg : ∀ i, (g i).length = m) (d : ℕ) :
    (L.flatMap f).take d = (L.flatMap g).take d ↔
      ∀ i ∈ L, (f i).take (d - L.idxOf i*m) = (g i).take (d - L.idxOf i*m) := by
  induction L generalizing d with
  | nil => simp
  | cons i L ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have offset (j : ι) (mem : j ∈ L) :
        d - (i :: L).idxOf j * m = d - m - L.idxOf j * m := by
      have ne : i ≠ j := fun e => fresh (e.symm ▸ mem)
      rw [List.idxOf_cons_ne L ne,Nat.succ_mul,Nat.add_comm,Nat.sub_sub]
    rw [List.flatMap_cons,List.flatMap_cons,List.take_append,List.take_append,hf,hg,
      List.forall_mem_cons,List.idxOf_cons_self,Nat.zero_mul,Nat.sub_zero]
    constructor
    · intro eq
      obtain ⟨head,tail⟩ := List.append_inj eq (by simp only [List.length_take,hf,hg])
      refine ⟨head,fun j mem => ?_⟩
      rw [offset j mem]
      exact (ih distinct (d-m)).mp tail j mem
    · rintro ⟨head,tail⟩
      rw [head,List.append_cancel_left_eq,ih distinct (d-m)]
      intro j mem
      rw [← offset j mem]
      exact tail j mem

end GraphCounting.Wilf.Insertion.Strip
