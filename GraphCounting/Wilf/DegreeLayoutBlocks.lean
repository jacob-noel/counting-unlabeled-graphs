module

public import GraphCounting.Wilf.DegreeLayoutGraph
public import GraphCounting.Wilf.DegreeLayoutSlots
public import GraphCounting.Wilf.InsertionStripInputs

/-! # The initial blocks inside the identity strips

The low fixed points are an initial segment in label order. Within
this segment the order embedding used to define strip vertices is
literally the inclusion. Every middle vertex therefore supplies a
column of every initial block.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Layout

open Finset Insertion Insertion.Strip
open scoped Classical

abbrev identity (n : ℕ) := (1 : Equiv.Perm (Fin n))

def side (n d : ℕ) (c : Cycles (identity n)) :=
  decide (c.out.val = n-1 ∧ (n-1)/2 < d)

theorem side_at {n : ℕ} (d : ℕ) (i : Fin n) :
    side n d (classOf (identity n) i) = decide (i.val = n-1 ∧ (n-1)/2 < d) := by
  unfold side
  rw [show (classOf (identity n) i).out = i from fixed_class rfl (classOf_out _ _)]

theorem mem_low {n : ℕ} (d : ℕ) (i : Fin n) :
    i ∈ points (side n d) false ↔ i.val < n - delta n d := by
  rw [points, mem_filter,side_at]
  simp only [mem_univ,identity,Equiv.Perm.one_apply,true_and,decide_eq_false_iff_not]
  unfold delta
  split <;> omega

theorem low_size (n d : ℕ) : (points (side n d) false).card = n - delta n d := by
  let f : Fin (n - delta n d) → Fin n := Fin.castLE (Nat.sub_le _ _)
  have eq : points (side n d) false = univ.image f := by
    ext i
    rw [mem_low,mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,mem_univ _,rfl⟩,
      fun ⟨j,_,e⟩ => e ▸ (show (f j).val < n - delta n d from j.isLt)⟩
  rw [eq,card_image_of_injective _ (Fin.castLE_injective _),card_univ,Fintype.card_fin]

theorem low_vertex (B : Block (side n d) a) (low : B.1 = false) (i : Fin a) :
    (vertex B i).val = a*B.2.val+i.val := by
  obtain ⟨b,j⟩ := B
  change b = false at low
  subst b
  let S := points (side n d) false
  have le : S.card ≤ n := (low_size n d).le.trans (Nat.sub_le _ _)
  have inside (x : Fin S.card) : Fin.castLE le x ∈ S :=
    (mem_low d _).mpr (x.isLt.trans_eq (low_size n d))
  have eq := orderEmbOfFin_unique rfl inside (Fin.strictMono_castLE le)
  unfold vertex
  rw [← eq]
  rfl

namespace Params

variable {n s T a k d : ℕ} (p : Params n s T a k d)

include p in
theorem low_count : s ≤ (points (side n d) false).card := by
  rw [low_size]
  have := p.size
  unfold delta
  split <;> omega

def block (p : Params n s T a k d) (j : Fin (s/a)) : Block (side n d) a :=
  ⟨false,⟨j.val,j.isLt.trans_le (Nat.div_le_div_right p.low_count)⟩⟩

def initial (p : Params n s T a k d) := univ.image p.block

theorem initial_card : p.initial.card = s/a := by
  have inject : Function.Injective p.block := by
    intro i j h
    exact Fin.ext (congrArg (fun B : Block (side n d) a => B.2.val) h)
  rw [initial,card_image_of_injective _ inject,card_univ,Fintype.card_fin]

theorem initial_low {B : Block (side n d) a} (h : B ∈ p.initial) : B.1 = false := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rfl

theorem earlier {B : Block (side n d) a} (h : B ∈ p.initial) (i : Fin a) :
    (vertex B i).val < s := by
  rw [low_vertex B (p.initial_low h)]
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have le := (Nat.le_div_iff_mul_le (show 0 < a by have := p.height; omega)).mp j.isLt
  rw [Nat.succ_mul,Nat.mul_comm j.val] at le
  change a*j.val+i.val < s
  omega

theorem clear (B : Block (side n d) a) (h : B ∈ p.initial) (i : Fin a) (j : Fin T) :
    vertex B i ≠ p.middle j := by
  intro eq
  have le := p.earlier h i
  rw [eq,p.middle_val] at le
  omega

theorem middle_low (j : Fin T) : side n d (classOf (identity n) (p.middle j)) = false := by
  rw [side_at,p.middle_val,decide_eq_false_iff_not]
  have := p.size
  omega

def column {B : Block (side n d) a} (h : B ∈ p.initial) (j : Fin T) : Column B :=
  ⟨p.middle j,rfl,Or.inr ⟨(p.initial_low h).trans (p.middle_low j).symm,fun i => by
    change (vertex B i).val < (p.middle j).val
    rw [p.middle_val]
    exact (p.earlier h i).trans_le (Nat.le_add_right _ _)⟩⟩

end Params

end GraphCounting.Wilf.Degrees.Layout
