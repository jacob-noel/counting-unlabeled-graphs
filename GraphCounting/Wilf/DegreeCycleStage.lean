module

public import GraphCounting.Wilf.DegreeCycleReader
public import GraphCounting.Wilf.DegreeGridCopies

/-! # Addresses of the cycle join

A row tuple remains fixed while the prefix specifies a pair at each
visited vertex. The multiplicities give the permutation. All stored
side data for this stage reside in the pairs.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CycleJoin

open Insertion.Strip LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def blank {n : ℕ} (s : Shape n) : Table.Sides n := ⟨s, fun _ => false⟩

def valid (n q : ℕ) (h : Header) (ys w : List ℕ) :=
  tupleValid n q ys && decide (w.length < n) && pairConsistent n q h w

theorem valid_time {X : Type} {src : X ↪ List Bool} {n q : X → ℕ}
    {h : X → Header} {ys w : X → List ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hq : ComputableInPolyTime q src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => valid (n x) (q x) (h x) (ys x) (w x)) src encBool :=
  bool_and' (bool_and' (tupleValid_time hn hq hy) (unary_lt' hw.length_list' hn))
    (pairConsistent_time hn hq hh hw)

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

abbrev tree :=
  (Table.cycleTree (GridSplit.order p) (Fourier.Machine.H bits.length)).tree
    (Table.join_cycles k (allowedSet bits) PatternJoin.largeGrid)

def node (v : (tree p).stage.Node) : p.network.Node := .inr (.inr (.inr (.inl v)))

def key (v : (tree p).stage.Node) : Shape bits.length × List ℕ × List ℕ :=
  let t := (tree p).label v
  (t.1.1,rowTuple t.1.2,t.2.map (pairDigit (Fourier.Machine.H bits.length)))

theorem key_injective : Function.Injective (key p) := by
  intro v w e
  apply (tree p).unique
  have data := Prod.mk.inj (Prod.mk.inj e).2
  exact Prod.ext (Prod.ext (Prod.mk.inj e).1 (rowTuple_injective data.1))
    ((List.map_injective_iff.mpr (pairDigit_injective _)) data.2)

theorem valid_iff (s : Shape bits.length) (ys w : List ℕ) :
    valid bits.length (Fourier.Machine.H bits.length) (header (blank s)) ys w = true ↔
      ∃ v, key p v = (s,ys,w) := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,tupleValid_iff,decide_eq_true_eq,
    pairConsistent_iff]
  constructor
  · rintro ⟨⟨⟨y,rfl⟩,lt⟩,u,ok,rfl⟩
    rw [List.length_map] at lt
    have hit := (Table.cycleTree_valid_iff (GridSplit.order p) s y u).mpr ⟨by omega,ok⟩
    obtain ⟨v,eq⟩ := ((tree p).complete _ _).mpr hit
    exact ⟨v,by rw [key,eq]⟩
  · rintro ⟨v,eq⟩
    have ok := (tree p).valid v
    unfold key at eq
    generalize (tree p).label v = t at ok eq
    obtain ⟨⟨s',y⟩,u⟩ := t
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    obtain ⟨len,hit⟩ := (Table.cycleTree_valid_iff (GridSplit.order p) s' y u).mp ok
    have lt : u.length < bits.length := by have := p.order; omega
    exact ⟨⟨⟨y,rfl⟩,by rw [List.length_map]; exact lt⟩,u,hit,rfl⟩

theorem excess (v : (tree p).stage.Node) :
    p.network.excess (node p v) =
      -(Table.cycleTree (GridSplit.order p) (Fourier.Machine.H bits.length)).difference
        (Table.row k (allowedSet bits) PatternJoin.largeGrid)
        (fun t => ((Fourier.project bits.length.factorial _ t).val : ℤ)) ((tree p).label v) := by
  unfold node SignedInput.network Table.network
  erw [Stage.network_excess]
  unfold Table.calculation
  erw [Stage.excess_right,Stage.excess_right,Stage.excess_right,Stage.excess_left,Stage.excess_reverse]
  exact congrArg Neg.neg ((tree p).excess _ (by simp) v)

end GraphCounting.Wilf.Degrees.Reserve.Machine.CycleJoin
