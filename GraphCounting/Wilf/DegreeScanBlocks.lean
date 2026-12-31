module

public import GraphCounting.Wilf.DegreeLayoutRecord

/-! # The block indices in the prescribed layout

At most one label is high. Thus every full block lies among the
initial segment of low labels. A block's columns consist of every
label after its last row, including the possible high label.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout.Params

open Finset Insertion Insertion.Strip

def blockNumbers (n s a d : ℕ) :=
  (List.range ((n - delta n d)/a)).filter (fun j => decide (s/a ≤ j))

theorem mem_blockNumbers {n s a d j : ℕ} :
    j ∈ blockNumbers n s a d ↔ j < (n - delta n d)/a ∧ s/a ≤ j := by
  simp [blockNumbers]

theorem nodup_blockNumbers (n s a d : ℕ) : (blockNumbers n s a d).Nodup :=
  List.nodup_range.filter _

theorem pairwise_blockNumbers (n s a d : ℕ) : (blockNumbers n s a d).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

variable {n s T a k d : ℕ} (p : Params n s T a k d)

include p

theorem block_low (B : Block (side n d) a) : B.1 = false := by
  have high (v : Fin n) (h : v ∈ points (side n d) true) : v.val = n-1 := by
    have hv := (mem_filter.mp h).2.2
    rw [side_at,decide_eq_true_iff] at hv
    exact hv.1
  have small : (points (side n d) true).card ≤ 1 :=
    card_le_one.mpr fun v hv w hw => Fin.ext ((high v hv).trans (high w hw).symm)
  by_contra ne
  have side_eq : B.1 = true := Bool.eq_true_of_not_eq_false ne
  have lt := B.2.isLt
  have size : (points (side n d) B.1).card < a := by rw [side_eq]; exact small.trans_lt p.height
  exact Nat.not_lt_zero _ (lt.trans_eq (Nat.div_eq_of_lt size))

theorem block_label (B : Block (side n d) a) (i : Fin a) :
    (vertex B i).val = a*B.2.val + i.val :=
  low_vertex B (p.block_low B) i

theorem block_range (B : Block (side n d) a) :
    B.2.val < (n - delta n d)/a := by
  have size : (points (side n d) B.1).card = n - delta n d := by
    rw [p.block_low B,low_size]
  exact B.2.isLt.trans_eq (congrArg (· / a) size)

theorem column_iff (B : Block (side n d) a) (v : Fin n) :
    (∃ c : Column B, c.val = v) ↔ a*(B.2.val+1) ≤ v.val := by
  have pos : 0 < a := by have := p.height; omega
  constructor
  · rintro ⟨⟨w,_,later⟩,rfl⟩
    change a*(B.2.val+1) ≤ w.val
    rcases later with high | ⟨_,after⟩
    · have side_eq : side n d (classOf (identity n) w) = true := by
        rw [p.block_low B] at high
        exact Bool.eq_true_of_not_eq_false (ne_of_gt high)
      rw [side_at,decide_eq_true_iff] at side_eq
      have bound := (Nat.le_div_iff_mul_le pos).mp (p.block_range B)
      rw [Nat.mul_comm,delta,ite_eq_left side_eq.2,← side_eq.1] at bound
      exact bound
    · let i : Fin a := ⟨a-1,by omega⟩
      have lt : (vertex B i).val < w.val := after i
      rw [p.block_label B i] at lt
      rw [Nat.mul_succ]
      dsimp only [i] at lt
      omega
  · intro bound
    refine ⟨⟨v,rfl,?_⟩,rfl⟩
    rw [p.block_low B]
    cases side n d (classOf (identity n) v) with
    | true => exact Or.inl (by decide)
    | false =>
      refine Or.inr ⟨rfl,fun i => ?_⟩
      change (vertex B i).val < v.val
      rw [p.block_label]
      rw [Nat.mul_succ] at bound
      omega

theorem block_ext {B C : Block (side n d) a} (eq : B.2.val = C.2.val) : B = C := by
  have same := (p.block_low B).trans (p.block_low C).symm
  obtain ⟨b,i⟩ := B
  obtain ⟨c,j⟩ := C
  change b = c at same
  subst c
  cases Fin.ext (show i.val = j.val from eq)
  rfl

theorem initial_iff (B : Block (side n d) a) : B ∈ p.initial ↔ B.2.val < s/a := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.isLt
  · intro h
    exact mem_image.mpr ⟨⟨B.2.val,h⟩,mem_univ _,p.block_ext rfl⟩

noncomputable def laterEquiv (p : Params n s T a k d) :
    {B // B ∉ p.initial} ≃ {j // j ∈ blockNumbers n s a d} :=
  Equiv.ofBijective (fun B => ⟨B.val.2.val,mem_blockNumbers.mpr
    ⟨p.block_range B.val,le_of_not_gt (fun h => B.property ((p.initial_iff B.val).mpr h))⟩⟩) (by
      constructor
      · intro B C eq
        exact Subtype.ext (p.block_ext (congrArg Subtype.val eq))
      · rintro ⟨j,hj⟩
        obtain ⟨lt,le⟩ := mem_blockNumbers.mp hj
        let B : Block (side n d) a := ⟨false,⟨j,by rwa [low_size]⟩⟩
        exact ⟨⟨B,fun h => Nat.not_lt.mpr le ((p.initial_iff B).mp h)⟩,rfl⟩)

theorem laterEquiv_val (B : {B // B ∉ p.initial}) :
    (p.laterEquiv B).val = B.val.2.val := rfl

end GraphCounting.Wilf.Degrees.Layout.Params
