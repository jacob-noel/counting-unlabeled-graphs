module

public import GraphCounting.Wilf.DegreeReadyReservation
public import GraphCounting.Wilf.DegreeTypeHeader

/-! # Recognizing a position from the integer input of Table 11.1

The header and matrix prescribe a single retained pattern. An input
procedure returns its undivided weight and returns zero on malformed or
discarded patterns. The decoder supplies division and the range test.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine

abbrev Weight := Prepared × Header × Board → ℕ

def within (mass : Weight) (x : Prepared) (v : View) : Bool :=
  decide (v.2.2 < mass (x,v.1,v.2.1) / x.1.length.factorial)

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encWeightInput := encProd encPrepared (encProd encHeader encBoard)

theorem within_time {X : Type} {src : X ↪ List Bool} {x : X → Prepared} {v : X → View}
    {mass : Weight} (hm : ComputableInPolyTime mass encWeightInput encNat)
    (hx : ComputableInPolyTime x src encPrepared) (hv : ComputableInPolyTime v src encView) :
    ComputableInPolyTime (fun i => within mass (x i) (v i)) src encBool := by
  have input := hm.comp (hx.prod (hv.fst'.prod hv.snd'.fst'))
  exact binary_lt' hv.snd'.snd' (binary_div' input (binary_factorial.comp (length_bits.comp hx.fst')))

noncomputable section

open scoped Classical

variable {n a k : ℕ} {S : Finset ℕ}

def startGraph (ha : 0 < a) (j : Table.Start n a k) : SimpleGraph (Fin n) :=
  (realize j.1.2 a ⟨j.2.val,fun _ _ => ⟨0,ha⟩⟩).val

/-- Every binary index fits in the same field, before any pattern is read. -/
theorem position_bound (bound : ∀ r ∈ S, min r (n-1-r) ≤ k) (z : Upper.Floor n a k S) :
    z.2.val < 2^(n*n) := by
  have le := (Upper.floors_le a bound).trans ((Degrees.count_le n _).trans (u_le n))
  rw [Fintype.card_sigma] at le
  have one := Finset.single_le_sum (f := fun j : Table.Start n a k =>
    Fintype.card (Fin (Table.weight a k S j / n.factorial)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ z.1)
  apply z.2.isLt.trans_le
  exact (Fintype.card_fin _).symm.trans_le (one.trans le)

variable {bits : List Bool} {d : ℕ} {mass : Weight}

abbrev Starts (bits : List Bool) (k : ℕ) :=
  Table.Start bits.length (blockSize bits.length k) k

structure ComputesWeight (mass : Weight) (bits : List Bool) (k d : ℕ) : Prop where
  value : ∀ j : Starts bits k,
    mass ((bits,k,d),header j.1,board (startGraph (positive _ _) j)) =
      Table.weight (blockSize bits.length k) k (allowedSet bits) j
  support : ∀ b : Table.Sides bits.length, ∀ G : Board, 0 < mass ((bits,k,d),header b,G) →
    ∃ j : Starts bits k, j.1 = b ∧ board (startGraph (positive _ _) j) = G

theorem ComputesWeight.accepts (h : ComputesWeight mass bits k d) (p : Ready bits k d)
    (z : p.network.Position) :
    within mass (bits,k,d) (p.positionView z) = true := by
  rw [within,decide_eq_true_eq]
  change z.2.val < mass ((bits,k,d),header z.1.1,board (startGraph (positive _ _) z.1)) /
    bits.length.factorial
  erw [h.value z.1]
  exact z.2.isLt

theorem ComputesWeight.exists_position (h : ComputesWeight mass bits k d) (p : Ready bits k d)
    (b : Table.Sides bits.length) (G : Board) (i : ℕ)
    (ok : within mass (bits,k,d) (header b,G,i) = true) :
    ∃ z : p.network.Position, p.positionView z = (header b,G,i) := by
  have lt : i < mass ((bits,k,d),header b,G) / bits.length.factorial :=
    of_decide_eq_true ok
  obtain ⟨j,rfl,rfl⟩ := h.support b G (lt_of_le_of_lt (Nat.zero_le _) (lt.trans_le
    (Nat.div_le_self _ _)))
  rw [h.value] at lt
  exact ⟨⟨j,⟨i,lt⟩⟩,rfl⟩

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
