module

public import GraphCounting.Wilf.DegreeTypeStage
public import GraphCounting.Wilf.DegreeTypeReader

/-! # Signed copies of the final type join -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def typeScore (z : Prepared) (ys w : List ℕ) (i : ℕ) :=
  let n := z.1.length
  if TypeJoin.valid n (Fourier.Machine.H n) ys w then
    reverseScore n (n+1) (typeResidue n z.1 ys) w i
  else 0

theorem typeScore_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared}
    {ys w : X → List ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => typeScore (z x) (ys x) (w x) (i x)) src encIntBin := by
  have n := length_bits.comp hz.fst'
  have valid := TypeJoin.valid_time n (Fourier.Machine.grid_time.comp n) hy hw
  refine valid.ite (reverseScore_time n (unary_add' n (const 1)) ?_ hw hi) (const 0)
  have x := fst src (encList encUnary)
  exact typeResidue_time (n.comp x) (hz.fst'.comp x) (hy.comp x) (snd _ _)

namespace TypeJoin

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

theorem score (v : (tree p).stage.Node) (i : ℕ) :
    let t := key p v
    let c := p.network.carry (node p v)
    typeScore (bits,k,0) t.1 t.2 i = if i < c.natAbs then c.sign else 0 := by
  have check := (valid_iff p (key p v).1 (key p v).2).mpr ⟨v,rfl⟩
  dsimp only [typeScore]
  rw [ite_eq_left check,← localScore_eq p.network (node p v) rfl i,excess]
  have valid := (tree p).valid v
  dsimp only [key]
  generalize (tree p).label v = t at valid ⊢
  obtain ⟨y,w⟩ := t
  have len : w.length ≤ bits.length-1 := valid.1
  have := p.order
  exact reverseScore_eq (Equiv.refl _) _ _ w i (fun u hu => congrArg (fun a : ℕ => (a : ℤ))
    (typeResidue_eq bits.length k bits rfl (Fourier.Machine.actual p.order)
      (GridSplit.order p) p.bound y u (by omega)))

theorem typeScore_copy (v : (tree p).stage.Node) (ys w : List ℕ)
    (eq : key p v = (ys,w)) (i : Fin (p.network.carry (node p v)).natAbs) :
    typeScore (bits,k,0) ys w i.val = p.network.sign ⟨node p v,i⟩ := by
  have h := score p v i.val
  dsimp only at h
  rw [eq,ite_eq_left i.isLt] at h
  exact h

theorem typeScore_invalid (ys w : List ℕ) (i : ℕ)
    (bad : ¬∃ v, key p v = (ys,w) ∧ i < (p.network.carry (node p v)).natAbs) :
    typeScore (bits,k,0) ys w i = 0 := by
  by_cases hit : ∃ v, key p v = (ys,w)
  · obtain ⟨v,eq⟩ := hit
    have h := score p v i
    dsimp only at h
    rw [eq,ite_eq_right (fun lt => bad ⟨v,eq,lt⟩)] at h
    exact h
  · dsimp only [typeScore]
    exact ite_eq_right (mt (valid_iff p ys w).mp hit)

end TypeJoin

end GraphCounting.Wilf.Degrees.Reserve.Machine
