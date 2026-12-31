import BoundedWitness
import MaskBoard

/-! # Testing the radius of the allowed-degree mask

A set bit is permitted exactly when its index or its complementary
degree lies within the fixed bound. The empty mask passes as well.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open Turing.MultiTapeTM ComputableInPolyTime Insertion.Upper

def smallMask (k : ℕ) (bits : List Bool) : Bool :=
  (List.range bits.length).all fun d =>
    if bits.getD d false then decide (min d (bits.length-1-d) ≤ k) else true

theorem smallMask_iff (k : ℕ) (bits : List Bool) :
    smallMask k bits = true ↔ radius bits.length (allowedSet bits) ≤ k := by
  rw [smallMask,List.all_eq_true,radius,Finset.sup_le_iff]
  constructor
  · intro test d hd
    obtain ⟨mem,on⟩ := Finset.mem_filter.mp hd
    simpa [List.getD_eq_getElem?_getD,on] using test d (List.mem_range.mpr (Finset.mem_range.mp mem))
  · intro bound d hd
    split
    next on =>
      apply decide_eq_true
      have lt := List.mem_range.mp hd
      exact bound d (by simpa [allowedSet,lt] using on)
    · rfl

theorem smallMask_poly (k : ℕ) : ComputableInPolyTime (smallMask k) encBits encBool := by
  apply allWithInput (range.comp bitsToList.length_list')
  have bits := bitsToList.comp (fst encBits encUnary)
  have d := snd encBits encUnary
  have mirror := unary_sub' (unary_sub' bits.length_list' (const 1)) d
  have dist := unary_min.comp (d.prod mirror)
  exact (listGetDWithInput bits d false).ite (unary_le' dist (const k)) (const true)

end GraphCounting.Wilf.Degrees.Bounded.Machine
