module

public import GraphCounting.Wilf.DegreeGridGate

/-! # Reading the grid edge of Table 11.1

Each pattern is supplied in its standard realization. Inconsistent
grid prefixes contribute zero. For every consistent prefix the
weighted strip tables sum over exactly the unvisited cycles.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine Reflection.Machine
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def gridResidue (m a : ℕ) (bits : List Bool) (h : Header) (G : Board) (u : List ℕ) : ℕ :=
  if gridConsistent bits.length (Fourier.Machine.H m) h u then
    scaledResidue m bits.length h
      (weightedValue m bits.length a h G (gridGate m bits h u))
  else 0

theorem gridResidue_time {X : Type} {src : X ↪ List Bool}
    {m a : X → ℕ} {bits : X → List Bool} {h : X → Header} {G : X → Board} {u : X → List ℕ}
    (hm : ComputableInPolyTime m src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hG : ComputableInPolyTime G src encBoard)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => gridResidue (m x) (a x) (bits x) (h x) (G x) (u x))
      src encNat := by
  have n := length_bits.comp hb
  refine (gridConsistent_time n (grid_time.comp hm) hh hu).ite
    (scaledResidue_time hm n hh (weightedValue_time hm n ha hh hG ?_)) (const 0)
  have x := fst src (encProd encUnary encUnary)
  have args := snd src (encProd encUnary encUnary)
  exact gridGate_time (hm.comp x) (hb.comp x) (hh.comp x) (hu.comp x) args.fst' args.snd'

variable {n a k : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)
    (b : Table.Sides n) (ha : 0 < a) (P : Table.Retained a k b)

include len in
theorem gridResidue_eq (same : N m = n) (pos : 0 < n)
    (u : List (ZMod (Fourier.Machine.H m))) :
    gridResidue m a bits (header b) (board (startGraph ha ⟨b,P⟩)) (u.map ZMod.val) =
      (Fourier.project n.factorial (Fourier.Machine.H m)
        ((Table.gridTree pos a k (Fourier.Machine.H m)).value
          (Table.split a k (allowedSet bits) (same ▸ large m)) ⟨b,P⟩ u)).val := by
  subst same
  let R : Record b.2 a := ⟨P.val,fun _ _ => ⟨0,ha⟩⟩
  have hs : ∀ i ∈ allowedSet bits, i < N m := fun _ e => (Ready.lt e).trans_eq len
  rw [gridResidue,len]
  split
  next good =>
    obtain ⟨x,eq⟩ := (gridConsistent_map_iff b u).mp good
    rw [← eq,Table.gridTree_cut pos b P _ _ hs x,List.map_take]
    have digits : (Table.cycleWord (Table.rep b.1) x).map ZMod.val = gridIndices x := by
      rw [Table.cycleWord,List.map_ofFn]
      rfl
    rw [digits,show board (startGraph ha ⟨b,P⟩) = matrixOf R from rfl,
      weightedValue_eq m b R _ _ (gridGate_eq m bits len b x u.length),scaledResidue_eq]
  next bad =>
    rw [Table.gridTree_zero pos b P _ _ u (mt (gridConsistent_map_iff b u).mpr bad)]
    simp

end GraphCounting.Wilf.Degrees.Reserve.Machine
