module

public import GraphCounting.Wilf.DegreeGridStage

/-! # Signed copies at the grid split

The labels of the split are exactly the descriptions that pass the
rank, depth and cycle checks. On that image the score computes the
signed multiplicity of the corresponding node of the whole network.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.GridSplit

open Insertion.Strip LocalDivision
open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)
    (b : Table.Sides bits.length)

theorem key_of_checks (r : ℕ) (u : List ℕ)
    (rank : (readPattern bits.length (blockSize bits.length k) k (header b) r).1 = true)
    (lt : u.length < bits.length)
    (ok : gridConsistent bits.length (Fourier.Machine.H bits.length) (header b) u = true) :
    ∃ v, key p v = (b,r,u) := by
  obtain ⟨P,matrix,code⟩ := (readPattern_iff b (positive _ k) k r _).mp (Prod.ext rank rfl)
  rw [← matrix,writePattern_eq] at code
  obtain ⟨x,digits⟩ := (gridConsistent_iff b u).mp ok
  let w := (Table.cycleWord (Table.rep b.1) x).take u.length
  have word : w.map ZMod.val = u := by
    unfold w
    rw [List.map_take,Table.cycleWord,List.map_ofFn]
    exact digits
  have len : w.length = u.length := by rw [← List.length_map (f := ZMod.val),word]
  have valid := (Table.gridTree_valid_iff (order p) b P w).mpr
    ⟨by omega,x,by rw [len]⟩
  obtain ⟨v,label⟩ := ((tree p).complete _ _).mpr valid
  exact ⟨v,by rw [key,label]; exact Prod.ext rfl (Prod.ext code word)⟩

theorem score (v : (tree p).stage.Node) (i : ℕ) :
    let t := key p v
    let c := p.network.carry (node p v)
    gridScore (bits,k,0) (header t.1) t.2.1 t.2.2 i = if i < c.natAbs then c.sign else 0 := by
  dsimp only [key]
  rw [← localScore_eq p.network (node p v) rfl i,excess]
  have valid := (tree p).valid v
  generalize (tree p).label v = t at valid ⊢
  obtain ⟨⟨b,P⟩,u⟩ := t
  obtain ⟨len,ok⟩ := (Table.gridTree_valid_iff (order p) b P u).mp valid
  have check := (gridConsistent_map_iff b u).mpr ok
  have lt : (u.map ZMod.val).length < bits.length := by
    rw [List.length_map]
    have := order p
    omega
  dsimp only [address,gridScore]
  rw [readPattern_rank,decide_eq_true lt,check]
  dsimp only [Bool.true_and,ite_true]
  exact splitScore_eq _ _ (fun w => congrArg (fun z : ℕ => (z : ℤ))
    (gridResidue_eq bits.length bits rfl b (positive _ _) P (Fourier.Machine.actual p.order)
      (order p) w)) u i

theorem gridScore_copy (v : (tree p).stage.Node) (r : ℕ) (u : List ℕ)
    (eq : key p v = (b,r,u)) (i : Fin (p.network.carry (node p v)).natAbs) :
    gridScore (bits,k,0) (header b) r u i.val = p.network.sign ⟨node p v,i⟩ := by
  have h := score p v i.val
  dsimp only at h
  rw [eq,ite_eq_left i.isLt] at h
  exact h

theorem gridScore_invalid (r : ℕ) (u : List ℕ) (i : ℕ)
    (bad : ¬∃ v, key p v = (b,r,u) ∧ i < (p.network.carry (node p v)).natAbs) :
    gridScore (bits,k,0) (header b) r u i = 0 := by
  by_cases hit : ∃ v, key p v = (b,r,u)
  · obtain ⟨v,eq⟩ := hit
    have h := score p v i
    dsimp only at h
    rw [eq,ite_eq_right (fun lt => bad ⟨v,eq,lt⟩)] at h
    exact h
  · dsimp only [gridScore]
    apply ite_eq_right
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => hit (key_of_checks p b r u h.1.1 h.1.2 h.2)

end GraphCounting.Wilf.Degrees.Reserve.Machine.GridSplit
