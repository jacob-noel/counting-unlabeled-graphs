module

public import GraphCounting.Wilf.DegreeLabelBounds

/-! # The rank field before padding (Lemma 11.1)

Only the grid split and a nonempty pattern prefix use a rank.
For either one, q retained patterns need exactly size(q−1) bits.
This width is computed from the type and sides. The same bound
works when q is zero, since only the root can remain in that tree.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion Insertion.Strip Finset
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def rankBits (z : Prepared) (t : Label) : ℕ :=
  let n := z.1.length
  let k := z.2.1
  let len := patternWidth n (blockSize n k) k (decodeHeader n t.2.1)
  if t.1 = 0 then len
  else if t.1 = 1 then (if t.2.2.2.2.2 = [0] then 0 else len)
  else 0

theorem rankBits_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared} {t : X → Label}
    (hz : ComputableInPolyTime z src encPrepared) (ht : ComputableInPolyTime t src encLabel) :
    ComputableInPolyTime (fun x => rankBits (z x) (t x)) src encUnary := by
  have n := length_bits.comp hz.fst'
  have k := hz.snd'.fst'
  have len := patternWidth_time n (blockSize_poly n k) k (decodeHeader_time n ht.snd'.fst')
  exact ite_decide (decide_eq' ht.fst' (const 0)) len
    (ite_decide (decide_eq' ht.fst' (const 1))
      (ite_decide (decide_eq' ht.snd'.snd'.snd'.snd'.snd' (const [0])) (const 0) len) (const 0))

/-- Converting (11.6) into an integral field length costs at most one bit. -/
theorem patternWidth_bound {n k : ℕ} (hk : 0 < k) (mid : 2*k ≤ n-1) (b : Table.Sides n) :
    (patternWidth n (blockSize n k) k (header b) : ℝ) ≤ 12*n + theta*reference n k + 1 := by
  rw [patternWidth_eq b (positive n k), Fintype.card_subtype]
  have estimate := pattern_count hk mid b.2
  have nonneg : 0 ≤ 12*(n:ℝ) + theta*reference n k := by
    have h := (Lower.reference_bounds hk mid).1
    have pos : 0 ≤ reference n k := le_trans (by positivity) h
    unfold theta
    positivity
  generalize #{P : Pattern b.2 (blockSize n k) | patternCost P ≤ n*k} = q at estimate ⊢
  by_cases big : 0 < q-1
  · have le := (Lower.rank_width big).1.trans (Nat.sub_le q 1)
    have r : (2:ℝ)^(((q-1).size-1 : ℕ) : ℝ) ≤ q := by
      rw [Real.rpow_natCast]
      exact_mod_cast le
    have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp (r.trans estimate)
    rw [Nat.cast_sub (Nat.size_pos.mpr big),Nat.cast_one] at h
    exact sub_le_iff_le_add.mp h
  · rw [show q-1 = 0 by omega]
    simpa using add_nonneg nonneg (by norm_num : (0:ℝ) ≤ 1)

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

include p in
private theorem noRank :
    (0:ℝ) ≤ 12*bits.length + theta*reference bits.length k + 1 := by
  have hk := p.nonzero
  have pos : 0 ≤ reference bits.length k :=
    le_trans (by positivity) (Lower.reference_bounds hk p.mid).1
  unfold theta
  positivity

/-- The binary rank fits the short field, which satisfies (11.6) up to rounding. -/
theorem rank_bounds (c : p.network.Copy) :
    let t := label p c
    let r := rankBits (bits,k,0) t
    t.2.2.1.size ≤ r ∧ r ≤ rankLimit bits.length k ∧
      (r:ℝ) ≤ 12*bits.length + theta*reference bits.length k + 1 := by
  have hk := p.nonzero
  have zero := noRank p
  rcases c with ⟨v,i⟩
  rcases v with v|v|v|v|v
  · let t := ((GridSplit.tree p).label v).1
    dsimp only [label,stamp,Sum.elim,gridLabel,GridSplit.key,GridSplit.address,rankBits]
    rw [ite_eq_left rfl,decode_headBits]
    refine ⟨?_,p.pattern_width t.1,patternWidth_bound hk p.mid t.1⟩
    rw [patternWidth_eq _ (positive _ _)]
    exact Nat.size_le_size (Nat.le_sub_one_of_lt (patternRank t.1 (positive _ _) k t.2).isLt)
  · let T := PatternJoin.preparedTree bits k
    let b := (T.label v).1.1
    let x := (T.label v).1.2
    let u := (T.label v).2
    let z := treeCode bits.length (blockSize bits.length k) k (header b) (u.map letterCode)
    let r := if z.1 = 0 then 0 else patternWidth bits.length (blockSize bits.length k) k (header b)
    simp only [label,stamp,Sum.elim,patternLabel,rankBits,decode_headBits,one_ne_zero,
      ite_false,ite_true,List.cons.injEq,and_true]
    change z.2.size ≤ r ∧ r ≤ rankLimit bits.length k ∧
      (r:ℝ) ≤ 12*bits.length + theta*reference bits.length k + 1
    by_cases root : u = []
    · have nil : z = (0,0) := by simp [z,treeCode,root,prefixCode_nil]
      simp [r,nil,zero]
    · have ne : z.1 ≠ 0 := by simp [z,treeCode,prefixCode,root]
      have rank := treeCode_width b (positive _ k) k x (T.valid v)
      rw [← patternWidth_eq b (positive _ k)] at rank
      rw [show r = _ from ite_eq_right ne]
      exact ⟨rank,p.pattern_width b,patternWidth_bound hk p.mid b⟩
  all_goals
    refine ⟨le_rfl,Nat.zero_le _,?_⟩
    change ((0:ℕ) : ℝ) ≤ _
    simpa using zero

theorem short_fits (c : p.network.Copy) :
    Fits bits.length (Fourier.Machine.H bits.length)
      (rankBits (bits,k,0) (label p c)) (label p c) :=
  let h := label_fits p c
  ⟨h.1,h.2.1,(rank_bounds p c).1,h.2.2.2⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
