module

public import GraphCounting.Wilf.DegreeWeightLayoutCorrect
public import GraphCounting.Wilf.DegreeWeightLayoutTime

/-! # Recognizing the pair orbits inside a strip

Both labels of a strip cell are fixed points. Its orbit therefore
consists of a single unordered pair, so testing both orders of the
given labels suffices to distinguish the cells from the outside bits.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def across (h : Header) (B : RowBlock) (i j : ℕ) : Bool :=
  (B.2.any fun r => decide (r = i)) && isColumn h B j

def inStrip (n a : ℕ) (h : Header) (i j : ℕ) : Bool :=
  (rowBlocks n a h).any fun B => across h B i j || across h B j i

private theorem across_iff {n a : ℕ} (b : Table.Sides n) (B : Block b.2 a) (i j : Fin n) :
    across (header b) (rowBlock B) i.val j.val = true ↔
      (∃ r, vertex B r = i) ∧ ∃ c : Column B, c.val = j := by
  rw [across,Bool.and_eq_true,isColumn_iff,List.any_eq_true]
  apply and_congr_left'
  constructor
  · rintro ⟨v,h,e⟩
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨r,Fin.ext (of_decide_eq_true e)⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨r,rfl⟩,decide_eq_true rfl⟩

theorem inStrip_iff {n : ℕ} (b : Table.Sides n) (a : ℕ) {i j : Fin n} (ne : i ≠ j) :
    inStrip n a (header b) i.val j.val = true ↔
      pairClass (Table.rep b.1) i j ne ∈ Set.range (cellOrbit (side := b.2) (a := a)) := by
  simp only [inStrip,List.any_eq_true,(rowBlocks_perm b a).mem_iff,List.mem_map,
    mem_toList,mem_univ,true_and,Bool.or_eq_true]
  constructor
  · rintro ⟨_,⟨B,rfl⟩,h⟩
    rw [across_iff b B i j,across_iff b B j i] at h
    rcases h with ⟨⟨r,rfl⟩,⟨v,rfl⟩⟩ | ⟨⟨r,rfl⟩,⟨v,rfl⟩⟩
    · exact ⟨(⟨B,v⟩,r),rfl⟩
    · exact ⟨(⟨B,v⟩,r),pairClass_swap _ _ _ (cells_ne B v r)⟩
  · rintro ⟨⟨⟨B,v⟩,r⟩,e⟩
    refine ⟨rowBlock B,⟨B,rfl⟩,?_⟩
    rw [across_iff b B i j,across_iff b B j i]
    obtain ⟨k,h⟩ := (pairClass_eq_iff (cells_ne B v r) ne).mp e
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (on_side B r).1,
      Equiv.Perm.pow_apply_eq_self_of_apply_eq_self v.property.1] at h
    exact h.imp (fun p => ⟨⟨r,p.1⟩,⟨v,p.2⟩⟩) (fun p => ⟨⟨r,p.1⟩,⟨v,p.2⟩⟩)

variable {X : Type} {src : X ↪ List Bool} {n a i j : X → ℕ} {h : X → Header} {B : X → RowBlock}

private theorem across_time (hh : ComputableInPolyTime h src encHeader)
    (hB : ComputableInPolyTime B src encRowBlock)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => across (h x) (B x) (i x) (j x)) src encBool := by
  refine bool_and' ?_ (isColumn_time hh hB hj)
  apply anyWithInput hB.snd'
  exact decide_eq' (snd src encUnary) (hi.comp (fst src encUnary))

theorem inStrip_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => inStrip (n x) (a x) (h x) (i x) (j x)) src encBool := by
  apply anyWithInput (rowBlocks_time hn ha hh)
  have p := fst src encRowBlock
  have block := snd src encRowBlock
  exact bool_or' (across_time (hh.comp p) block (hi.comp p) (hj.comp p))
    (across_time (hh.comp p) block (hj.comp p) (hi.comp p))

end GraphCounting.Wilf.Degrees.Reserve.Machine
