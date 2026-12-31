module

public import GraphCounting.Wilf.DegreeJoinScore
public import GraphCounting.Wilf.DegreeGridCopies

/-! # Addresses of the final type join

A complete row tuple and an initial list of cycle multiplicities
determine the node. The column recurrence already tests feasibility
of the multiplicities. First restrict each raw entry to 0 through n.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.TypeJoin

open Insertion.Strip LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

abbrev tree :=
  (columnWords (GridSplit.order p) (ZMod (Fourier.Machine.H bits.length))).tree
    (Table.join_types k (allowedSet bits) PatternJoin.largeGrid p.grid.1
      (fun _ e => Ready.lt e) p.bound)

def node (v : (tree p).stage.Node) : p.network.Node := .inr (.inr (.inr (.inr v)))

def key (v : (tree p).stage.Node) : List ℕ × List ℕ :=
  let t := (tree p).label v
  (rowTuple t.1,t.2.map Fin.val)

theorem key_injective : Function.Injective (key p) := by
  intro v w e
  apply (tree p).unique
  exact Prod.ext (rowTuple_injective (Prod.mk.inj e).1)
    ((List.map_injective_iff.mpr Fin.val_injective) (Prod.mk.inj e).2)

def valid (n q : ℕ) (ys w : List ℕ) :=
  tupleValid n q ys && rowDigits (n+1) w && Column.valid n w

theorem valid_time {X : Type} {src : X ↪ List Bool} {n q : X → ℕ} {ys w : X → List ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hq : ComputableInPolyTime q src encUnary)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => valid (n x) (q x) (ys x) (w x)) src encBool :=
  bool_and' (bool_and' (tupleValid_time hn hq hy)
    (rowDigits_time (unary_add' hn (const 1)) hw)) (Column.valid_poly hn hw)

theorem digits_iff {n : ℕ} (w : List ℕ) :
    rowDigits n w = true ↔ ∃ u : List (Fin n), u.map Fin.val = w := by
  simp only [rowDigits,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨w.attach.map (fun j => ⟨j.val,h j.val j.property⟩),by simp⟩
  · rintro ⟨u,rfl⟩ j h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact i.isLt

theorem valid_iff (ys w : List ℕ) :
    valid bits.length (Fourier.Machine.H bits.length) ys w = true ↔
      ∃ v, key p v = (ys,w) := by
  simp only [valid,Bool.and_eq_true,tupleValid_iff,digits_iff]
  constructor
  · rintro ⟨⟨⟨y,rfl⟩,u,rfl⟩,ok⟩
    have hit := (Column.valid_eq (GridSplit.order p) y u).mp ok
    obtain ⟨v,e⟩ := ((tree p).complete _ _).mpr hit
    exact ⟨v,by rw [key,e]⟩
  · rintro ⟨v,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨⟨⟨_,rfl⟩,_,rfl⟩,(Column.valid_eq (GridSplit.order p) _ _).mpr ((tree p).valid v)⟩

theorem excess (v : (tree p).stage.Node) :
    p.network.excess (node p v) =
      -(columnWords (GridSplit.order p) (ZMod (Fourier.Machine.H bits.length))).difference
        (Table.column k (allowedSet bits) PatternJoin.largeGrid)
        (fun t => ((Fourier.project bits.length.factorial _ t).val : ℤ)) ((tree p).label v) := by
  unfold node SignedInput.network Table.network
  erw [Stage.network_excess]
  unfold Table.calculation
  erw [Stage.excess_right,Stage.excess_right,Stage.excess_right,Stage.excess_right,Stage.excess_reverse]
  exact congrArg Neg.neg ((tree p).excess _ (by simp) v)

end GraphCounting.Wilf.Degrees.Reserve.Machine.TypeJoin
