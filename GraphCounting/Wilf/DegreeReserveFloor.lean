module

public import GraphCounting.Wilf.DegreeReserveProduct

/-! # Addresses in the integer part of a pattern (§12.1)

The quotient of the position by n^T is a rank among passing later
assignments. Its remainder is the original degree message. Restoring
the middle graph requires no choices from the initial strips.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion Insertion.Cost Insertion.Strip
open scoped Classical

variable {n a T k g : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}

theorem retained (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) (f : Passing S P) :
    patternCost P ≤ n*k := by
  rw [← cost_eq P f.val]
  exact cutoff bound _ ((cycle_passes (realize side a ⟨P,f.val⟩).property side S).mp f.property)

/-- None of the cells in the initial strips can represent a middle pair. -/
def Clear (I : Finset (Block side a)) (middle : Fin T ↪ Fin n) :=
  ∀ B ∈ I, ∀ i j, vertex B i ≠ middle j

def restriction (middle : Fin T ↪ Fin n) (f : Assignment P) :=
  (realize side a ⟨P,f⟩).val.comap middle

theorem restriction_eq {middle : Fin T ↪ Fin n} (clear : Clear I middle)
    {f h : Assignment P} (same : ∀ B ∉ I, f B = h B) :
    restriction middle f = restriction middle h := by
  apply SimpleGraph.ext
  funext i j
  by_cases eq : i = j
  · subst j
    simp
  have ne := middle.injective.ne eq
  let o := pairClass (1 : Equiv.Perm (Fin n)) _ _ ne
  change orbitBits (realize side a ⟨P,f⟩) o = orbitBits (realize side a ⟨P,h⟩) o
  rw [orbit_bits,orbit_bits]
  obtain ⟨⟨⟨B,v⟩,r⟩ | q,e⟩ := (positions side a).surjective o
  · change cellOrbit (side := side) (a := a) (⟨B,v⟩,r) = o at e
    have later : B ∉ I := by
      intro init
      obtain ⟨t,pair⟩ := (pairClass_eq_iff (cells_ne B v r) ne).mp e
      simp only [one_pow,Equiv.Perm.one_apply] at pair
      exact pair.elim (fun h => clear B init r i h.1) (fun h => clear B init r j h.1)
    rw [← e,propext (bits_cell _ B v r),propext (bits_cell _ B v r)]
    simp only [mask,same B later]
  · change q.val = o at e
    rw [← e,propext (bits_outside _ q),propext (bits_outside _ q)]

/-- Restriction of a passing assignment to the later strips. -/
def tail (I : Finset (Block side a)) (f : Passing S P) : Later S P I :=
  fun B => ⟨f.val B.val, pass_rows f B.val⟩

/-- Fill the discarded initial choices arbitrarily, then restrict. -/
def middleGraph (ha : 0 < a) (middle : Fin T ↪ Fin n) (l : Later S P I) :=
  restriction (P := P) middle (fun B =>
    if h : B ∈ I then fun _ => ⟨0,ha⟩ else (l ⟨B,h⟩).val)

theorem middleGraph_tail (ha : 0 < a) {middle : Fin T ↪ Fin n} (clear : Clear I middle)
    (f : Passing S P) : middleGraph ha middle (tail I f) = restriction middle f.val := by
  apply restriction_eq clear
  exact fun B h => dite_eq_right h

abbrev Rank (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a)) :=
  Later S P I ≃ Fin (Nat.card (Later S P I))

/-- With a rank for the later choices, a block of n^T consecutive
positions is available for every such choice. -/
def position (rank : Rank S P I) (f : Passing S P)
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i)
    (room : n.factorial * n^T ≤ a.factorial ^ (I.card*g))
    (digits : Fin T → Fin n) : Fin (input S P / n.factorial) :=
  let r := rank (tail I f)
  let j := finFunctionFinEquiv digits
  ⟨n^T * r.val + j.val, by
    have le := (Nat.mul_le_mul_left (n^T) r.isLt).trans (floor_capacity f enough room)
    rw [Nat.mul_succ] at le
    exact (Nat.add_lt_add_left j.isLt _).trans_le le⟩

theorem div_position (rank : Rank S P I) (f : Passing S P)
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i)
    (room : n.factorial * n^T ≤ a.factorial ^ (I.card*g))
    (digits : Fin T → Fin n) :
    (position rank f enough room digits).val / n^T = (rank (tail I f)).val := by
  have lt := (finFunctionFinEquiv digits).isLt
  have pos := Nat.zero_lt_of_lt lt
  simp only [position,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,add_zero]

theorem mod_position (rank : Rank S P I) (f : Passing S P)
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i)
    (room : n.factorial * n^T ≤ a.factorial ^ (I.card*g))
    (digits : Fin T → Fin n) :
    (position rank f enough room digits).val % n^T = (finFunctionFinEquiv digits).val := by
  simp only [position,Nat.mul_add_mod,Nat.mod_eq_of_lt (finFunctionFinEquiv digits).isLt]

/-- Decode only after checking the quotient. The final image check
will also reject unused ranks arising from altered last-vertex edges. -/
def decode (ha : 0 < a) (hn : 0 < n) (middle : Fin T ↪ Fin n)
    (rank : Rank S P I) (z : Fin (input S P / n.factorial)) :
    Option (SimpleGraph (Fin T) × (Fin T → Fin n)) :=
  if h : z.val / n^T < Nat.card (Later S P I) then
    some (middleGraph ha middle (rank.symm ⟨_,h⟩),
      finFunctionFinEquiv.symm ⟨z.val % n^T,Nat.mod_lt _ (Nat.pow_pos hn)⟩)
  else none

theorem decode_position (ha : 0 < a) (hn : 0 < n) {middle : Fin T ↪ Fin n}
    (clear : Clear I middle) (rank : Rank S P I) (f : Passing S P)
    (enough : ∀ B ∈ I, ∀ i, g ≤ hits (f.val B) i)
    (room : n.factorial * n^T ≤ a.factorial ^ (I.card*g))
    (digits : Fin T → Fin n) :
    decode ha hn middle rank (position rank f enough room digits) =
      some (restriction middle f.val,digits) := by
  simp only [decode,div_position,mod_position,Fin.isLt,dite_true,Fin.eta,
    Equiv.symm_apply_apply,middleGraph_tail ha clear]

end GraphCounting.Wilf.Degrees.Reserve
