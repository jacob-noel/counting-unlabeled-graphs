module

public import GraphCounting.Wilf.DegreeWeightedRows
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import Mathlib.Data.List.GetD

/-! # Polynomial bit time for the weighted recurrence

Only the current row persists through the fold. The scalar summation
caps its accumulator even on malformed inputs, so the bound on each
entry holds independently of the length or contents of the test rows.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip.WeightedRows

open Fourier.Machine Turing.MultiTapeTM ComputableInPolyTime

theorem state_bound (m l : ℕ) (W : List (List (List ℕ))) :
    (encList (encList encNat) (state m l W)).length ≤ (l+1) * (2 * baseCodec.width m + 1) := by
  induction W using List.reverseRecOn with
  | nil =>
    apply length_encList_le_mul (encList encNat) (by simp [state,initial])
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    rw [baseCodec.nat_eq]
    exact baseCodec.fits _ _
  | append_singleton W w _ =>
    rw [state,List.foldl_append,List.foldl_cons,List.foldl_nil,advance]
    apply length_encList_le_mul (encList encNat) (by simp)
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    exact baseCodec.reduce_bound baseCodec.add 0 _ _

variable {X : Type} {src : X ↪ List Bool} {m l r : X → ℕ}
  {W : X → List (List (List ℕ))} {w prior : X → List (List ℕ)}

private theorem initial_time (hm : ComputableInPolyTime m src encUnary)
    (hl : ComputableInPolyTime l src encUnary) :
    ComputableInPolyTime (fun x => initial (m x) (l x)) src (encList (encList encNat)) := by
  apply mapWithInput (range.comp (unary_add' hl (const 1)))
  exact baseCodec.nat_poly (hm.comp (fst _ encUnary))
    (ite_decide (unary_beq (snd src encUnary) (const 0)) (const 1) (const 0))

private theorem entry_time (hm : ComputableInPolyTime m src encUnary)
    (hp : ComputableInPolyTime prior src (encList (encList encNat)))
    (hw : ComputableInPolyTime w src (encList (encList encNat)))
    (hr : ComputableInPolyTime r src encUnary) :
    ComputableInPolyTime (fun x => entry (m x) (prior x) (w x) (r x)) src (encList encNat) := by
  apply baseCodec.total_poly hm (unary_add' hr (const 1))
  have p := fst src encUnary
  have j := snd src encUnary
  have coeff := baseCodec.nat_poly (hm.comp p) (binary_choose' (hr.comp p) j)
  have weight := listGetDWithInput (hw.comp p) j []
  have prev := listGetDWithInput (hp.comp p) (unary_sub' (hr.comp p) j) []
  exact baseCodec.mul_poly (hm.comp p) coeff (baseCodec.mul_poly (hm.comp p) weight prev)

private theorem advance_time (hm : ComputableInPolyTime m src encUnary)
    (hl : ComputableInPolyTime l src encUnary)
    (hp : ComputableInPolyTime prior src (encList (encList encNat)))
    (hw : ComputableInPolyTime w src (encList (encList encNat))) :
    ComputableInPolyTime (fun x => advance (m x) (l x) (prior x) (w x))
      src (encList (encList encNat)) := by
  apply mapWithInput (range.comp (unary_add' hl (const 1)))
  have p := fst src encUnary
  exact entry_time (hm.comp p) (hp.comp p) (hw.comp p) (snd _ encUnary)

theorem state_time (hm : ComputableInPolyTime m src encUnary)
    (hl : ComputableInPolyTime l src encUnary)
    (hW : ComputableInPolyTime W src (encList (encList (encList encNat)))) :
    ComputableInPolyTime (fun x => state (m x) (l x) (W x)) src (encList (encList encNat)) := by
  have bits := (baseCodec.width_time.comp hm).polyBounded
  have bound := (hl.polyBounded.add (.const 1)).mul (((PolyBounded.const 2).mul bits).add (.const 1))
  let row := encList (encList encNat)
  have p := fst (encProd (encProd encUnary encUnary) row) row
  apply foldlWith (step := fun q : ℕ × ℕ => advance q.1 q.2) (hm.prod hl) hW (initial_time hm hl)
    (advance_time p.fst'.fst' p.fst'.snd' p.snd' (snd _ row)) bound
  intro x i _
  exact state_bound (m x) (l x) ((W x).take i)

theorem count_time (hm : ComputableInPolyTime m src encUnary)
    (hl : ComputableInPolyTime l src encUnary)
    (hW : ComputableInPolyTime W src (encList (encList (encList encNat)))) :
    ComputableInPolyTime (fun x => count (m x) (l x) (W x)) src (encList encNat) :=
  listGetDWithInput (state_time hm hl hW) hl []

end GraphCounting.Wilf.Insertion.Strip.WeightedRows
