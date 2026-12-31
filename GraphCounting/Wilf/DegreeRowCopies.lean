module

public import GraphCounting.Wilf.DegreeRowStage

/-! # Signed copies at the determinant split

The last proper prefix has length n. Its outgoing edges use complete
tuples of length n+1, so every determinant evaluation lies in the
range of the cut identity.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.RowSplit

open Insertion.Strip LocalDivision
open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)
    (b : Table.Sides bits.length)

theorem key_of_checks (xs w : List ℕ)
    (grid : fullGrid bits.length (Fourier.Machine.H bits.length) (header b) xs = true)
    (le : w.length ≤ bits.length)
    (digits : rowDigits (Fourier.Machine.H bits.length) w = true) :
    ∃ v, key p v = (b,xs,w) := by
  obtain ⟨x,rfl⟩ := (fullGrid_iff b xs).mp grid
  obtain ⟨u,rfl⟩ := (rowDigits_iff w).mp digits
  rw [List.length_map] at le
  have valid := (Table.determinantTree_valid_iff b x u).mpr le
  obtain ⟨v,eq⟩ := ((tree p).complete _ _).mpr valid
  exact ⟨v,by rw [key,eq]; rfl⟩

theorem score (v : (tree p).stage.Node) (i : ℕ) :
    let t := key p v
    let c := p.network.carry (node p v)
    rowScore (bits,k,0) (header t.1) t.2.1 t.2.2 i = if i < c.natAbs then c.sign else 0 := by
  dsimp only [key]
  rw [← localScore_eq p.network (node p v) rfl i,excess]
  have valid := (tree p).valid v
  generalize (tree p).label v = t at valid ⊢
  obtain ⟨⟨b,x⟩,w⟩ := t
  have le := (Table.determinantTree_valid_iff b x w).mp valid
  have grid := (fullGrid_iff b (gridIndices x)).mpr ⟨x,rfl⟩
  have digits := (rowDigits_iff (q := Fourier.Machine.H bits.length) (w.map ZMod.val)).mpr ⟨w,rfl⟩
  dsimp only [address,rowScore]
  simp only [grid,List.length_map,decide_eq_true le,digits,Bool.true_and,ite_true]
  exact splitScore_eq_at _ _ w i (fun y hy => congrArg (fun z : ℕ => (z : ℤ))
    (rowResidue_eq bits.length bits rfl b x y k (Fourier.Machine.actual p.order)
      (hy.trans (Nat.add_le_add_right le 1))))

theorem rowScore_copy (v : (tree p).stage.Node) (xs w : List ℕ)
    (eq : key p v = (b,xs,w)) (i : Fin (p.network.carry (node p v)).natAbs) :
    rowScore (bits,k,0) (header b) xs w i.val = p.network.sign ⟨node p v,i⟩ := by
  have h := score p v i.val
  dsimp only at h
  rw [eq,ite_eq_left i.isLt] at h
  exact h

theorem rowScore_invalid (xs w : List ℕ) (i : ℕ)
    (bad : ¬∃ v, key p v = (b,xs,w) ∧ i < (p.network.carry (node p v)).natAbs) :
    rowScore (bits,k,0) (header b) xs w i = 0 := by
  by_cases hit : ∃ v, key p v = (b,xs,w)
  · obtain ⟨v,eq⟩ := hit
    have h := score p v i
    dsimp only at h
    rw [eq,ite_eq_right (fun lt => bad ⟨v,eq,lt⟩)] at h
    exact h
  · dsimp only [rowScore]
    apply ite_eq_right
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => hit (key_of_checks p b xs w h.1.1 h.1.2 h.2)

end GraphCounting.Wilf.Degrees.Reserve.Machine.RowSplit
