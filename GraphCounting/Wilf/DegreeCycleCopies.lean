module

public import GraphCounting.Wilf.DegreeCycleStage

/-! # Signed copies of the cycle join -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def cycleScore (z : Prepared) (h : Header) (ys w : List ℕ) (i : ℕ) :=
  let n := z.1.length
  let q := Fourier.Machine.H n
  if CycleJoin.valid n q h ys w then
    reverseScore n (2*q) (cycleResidue n z.2.1 z.1 h ys) w i
  else 0

theorem cycleScore_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared}
    {h : X → Header} {ys w : X → List ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared) (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => cycleScore (z x) (h x) (ys x) (w x) (i x)) src encIntBin := by
  have n := length_bits.comp hz.fst'
  have q := Fourier.Machine.grid_time.comp n
  have valid := CycleJoin.valid_time n q hh hy hw
  refine valid.ite (reverseScore_time n (unary_mul' (const 2) q) ?_ hw hi) (const 0)
  have x := fst src (encList encUnary)
  exact cycleResidue_time (n.comp x) (hz.snd'.fst'.comp x) (hz.fst'.comp x)
    (hh.comp x) (hy.comp x) (snd _ _)

namespace CycleJoin

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

theorem score (v : (tree p).stage.Node) (i : ℕ) :
    let t := key p v
    let c := p.network.carry (node p v)
    cycleScore (bits,k,0) (header (blank t.1)) t.2.1 t.2.2 i =
      if i < c.natAbs then c.sign else 0 := by
  have check := (valid_iff p (key p v).1 (key p v).2.1 (key p v).2.2).mpr ⟨v,rfl⟩
  dsimp only [cycleScore]
  rw [ite_eq_left check,← localScore_eq p.network (node p v) rfl i,excess]
  dsimp only [key]
  generalize (tree p).label v = t
  obtain ⟨⟨s,y⟩,w⟩ := t
  exact reverseScore_eq (pairAlphabet _) _ _ w i (fun u _ => congrArg (fun a : ℕ => (a : ℤ))
    (cycleResidue_eq bits.length bits rfl (blank s) y k (Fourier.Machine.actual p.order)
      (GridSplit.order p) u))

variable (s : Shape bits.length)

theorem cycleScore_copy (v : (tree p).stage.Node) (ys w : List ℕ)
    (eq : key p v = (s,ys,w)) (i : Fin (p.network.carry (node p v)).natAbs) :
    cycleScore (bits,k,0) (header (blank s)) ys w i.val = p.network.sign ⟨node p v,i⟩ := by
  have h := score p v i.val
  dsimp only at h
  rw [eq,ite_eq_left i.isLt] at h
  exact h

theorem cycleScore_invalid (ys w : List ℕ) (i : ℕ)
    (bad : ¬∃ v, key p v = (s,ys,w) ∧ i < (p.network.carry (node p v)).natAbs) :
    cycleScore (bits,k,0) (header (blank s)) ys w i = 0 := by
  by_cases hit : ∃ v, key p v = (s,ys,w)
  · obtain ⟨v,eq⟩ := hit
    have h := score p v i
    dsimp only at h
    rw [eq,ite_eq_right (fun lt => bad ⟨v,eq,lt⟩)] at h
    exact h
  · dsimp only [cycleScore]
    exact ite_eq_right (mt (valid_iff p s ys w).mp hit)

end CycleJoin

end GraphCounting.Wilf.Degrees.Reserve.Machine
