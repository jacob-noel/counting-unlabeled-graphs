module

public import Mathlib.Data.List.Basic

/-! # Reading the blocks of a proposed prefix

The input may stop inside a block, at a boundary, or in the final
padding. Empty slices impose no constraint on later blocks.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

def agreesUpTo (w u : List ℕ) : Prop := w.take u.length = u

def piece (u : List ℕ) (m i : ℕ) := (u.drop (i*m)).take m

theorem agreesUpTo.piece_eq {w u : List ℕ} {m i : ℕ}
    (h : agreesUpTo w (piece u m i)) (hw : w.length = m) :
    piece u m i = w.take (u.length-i*m) := by
  unfold agreesUpTo at h
  refine h.symm.trans ?_
  rw [List.take_eq_take_iff,hw,piece,List.length_take,List.length_drop]
  omega

theorem agrees_append (w tail u : List ℕ) :
    agreesUpTo (w ++ tail) u ↔
      agreesUpTo w (u.take w.length) ∧ agreesUpTo tail (u.drop w.length) := by
  have head : w.take (u.take w.length).length = w.take u.length := by
    rw [List.take_eq_take_iff,List.length_take]
    omega
  unfold agreesUpTo
  rw [List.take_append,head,List.length_drop]
  constructor
  · intro eq
    exact List.append_inj (eq.trans (List.take_append_drop w.length u).symm)
      (by rw [List.length_take,List.length_take]; omega)
  · rintro ⟨h,t⟩
    rw [h,t,List.take_append_drop]

theorem agrees_blocks {ι : Type} [BEq ι] [LawfulBEq ι] {m : ℕ} (L : List ι) (nd : L.Nodup)
    (f : ι → List ℕ) (hf : ∀ i, (f i).length = m) (tail u : List ℕ) :
    agreesUpTo (L.flatMap f ++ tail) u ↔
      (∀ i ∈ L, agreesUpTo (f i) (piece u m (L.idxOf i))) ∧
        agreesUpTo tail (u.drop (L.length*m)) := by
  induction L generalizing u with
  | nil => simp
  | cons i L ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have offset (j : ι) (mem : j ∈ L) :
        piece u m ((i::L).idxOf j) = piece (u.drop m) m (L.idxOf j) := by
      have ne : i ≠ j := fun h => fresh (h.symm ▸ mem)
      rw [piece,piece,List.idxOf_cons_ne L ne,List.drop_drop,Nat.succ_mul,Nat.add_comm]
    rw [List.flatMap_cons,List.append_assoc,agrees_append,hf,ih distinct,
      List.forall_mem_cons,List.idxOf_cons_self,List.length_cons,List.drop_drop,
      Nat.succ_mul,Nat.add_comm m,and_assoc]
    have first : piece u m 0 = u.take m := by simp [piece]
    rw [first]
    exact and_congr_right' (and_congr_left' (forall_congr' fun j =>
      forall_congr' fun mem => by rw [offset j mem]))

theorem index_map {ι : Type} [BEq ι] [LawfulBEq ι] {key : ι → ℕ} (inj : Function.Injective key)
    (L : List ι) (i : ι) : (L.map key).idxOf (key i) = L.idxOf i := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    by_cases e : j = i
    · simp [e]
    rw [List.map_cons,List.idxOf_cons_ne _ (inj.ne e),List.idxOf_cons_ne _ e,ih]

end GraphCounting.Wilf.Degrees.Reserve.Machine
