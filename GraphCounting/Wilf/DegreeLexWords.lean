module

public import GraphCounting.Wilf.DegreeReserveUnrank

/-! # The ordered list of strip slots and its row word -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip
open scoped Classical

attribute [local instance] slotOrder

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}

def slots (P : Pattern side a) (I : Finset (Block side a)) : List (Slot P I) :=
  univ.sort (· ≤ ·)

def letters (l : Later S P I) : List ℕ :=
  (slots P I).map fun v => (word l v).val

/-- The machine needs completion counts only for a valid earlier prefix
followed by a proposed row at the current slot. -/
def Counts (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a))
    (count : List ℕ → ℕ) : Prop :=
  ∀ (l : Later S P I) (v : Slot P I) (i : Fin a),
    count ((letters l).take ((slots P I).idxOf v) ++ [i.val]) = width S (word l) v i

end GraphCounting.Wilf.Degrees.Reserve.Machine
