module

public import GraphCounting.Wilf.LocalDivisionGraph
public import GraphCounting.Wilf.LocalDivisionTypes

/-! # Evaluating a column of the graph network

A list of the first j cycle counts is feasible precisely when its
prescribed cycles fit and the remaining labels either form one long
cycle or are absent. The value on each incoming edge of the join tree
uses the very same table as the outgoing edge.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Finset Coloring Types
open GraphCounting.Wilf.Membership (partitions mem_partitions M)

variable {n : ℕ} {β A : Type}

/-- A word of j multiplicities, interpreted as a multiset of cycle lengths. -/
def typePrefix (w : List (Fin (n+1))) : Multiset ℕ :=
  ∑ i : Fin w.length, Multiset.replicate (w.get i).val (i.val+1)

namespace typePrefix

variable (w : List (Fin (n+1)))

theorem mass : (typePrefix w).sum = ∑ i : Fin w.length, (w.get i).val * (i.val+1) := by
  simp only [typePrefix, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]

theorem bounds {x : ℕ} (hx : x ∈ typePrefix w) : 0 < x ∧ x ≤ w.length := by
  obtain ⟨i,_,h⟩ := Multiset.mem_sum.mp hx
  rw [(Multiset.mem_replicate.mp h).2]
  exact ⟨Nat.succ_pos _,i.isLt⟩

theorem count (i : Fin w.length) : (typePrefix w).count (i.val+1) = (w.get i).val := by
  simp only [typePrefix, Multiset.count_sum', Multiset.count_replicate,
    Nat.add_right_cancel_iff, Fin.val_inj, Fintype.sum_ite_eq']

theorem take_eq (le : w.length ≤ n) (s : Shape n) :
    (List.ofFn (multiplicity s)).take w.length = w ↔
      s.val.filter (· ≤ w.length) = typePrefix w := by
  have len : ((List.ofFn (multiplicity s)).take w.length).length = w.length := by
    simp [min_eq_left le]
  have entry (i : Fin w.length) :
      ((List.ofFn (multiplicity s)).take w.length)[i.val]'(by rw [len]; exact i.isLt) =
        w.get i ↔ s.val.count (i.val+1) = (w.get i).val := by
    rw [List.getElem_take, List.getElem_ofFn, ← Fin.val_inj]
    rfl
  constructor
  · intro h
    ext x
    by_cases hx : 0 < x ∧ x ≤ w.length
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.1.ne'
      let i : Fin w.length := ⟨k,hx.2⟩
      rw [Multiset.count_filter_of_pos (p := (· ≤ w.length)) hx.2, count w i]
      exact (entry i).mp (by simp [h])
    · have hw : x ∉ typePrefix w := fun e => hx (bounds w e)
      have hs : x ∉ s.val.filter (· ≤ w.length) := fun e =>
        hx ⟨(mem_partitions.mp s.property).2 x (Multiset.mem_filter.mp e).1,
          (Multiset.mem_filter.mp e).2⟩
      rw [Multiset.count_eq_zero_of_notMem hs, Multiset.count_eq_zero_of_notMem hw]
  · intro h
    refine List.ext_getElem len fun k _ hk => (entry ⟨k,hk⟩).mpr ?_
    have e := congrArg (Multiset.count (k+1)) h
    rw [Multiset.count_filter_of_pos (p := (· ≤ w.length)) (show k+1 ≤ w.length from hk), count w ⟨k,hk⟩] at e
    exact e

theorem feasible (le : w.length ≤ n) :
    (∃ s : Shape n, (List.ofFn (multiplicity s)).take w.length = w) ↔
      (typePrefix w).sum ≤ n ∧
        ((typePrefix w).sum = n ∨ w.length < n - (typePrefix w).sum) := by
  let p := typePrefix w
  constructor
  · rintro ⟨s,hs⟩
    have union := Multiset.filter_add_not (· ≤ w.length) s.val
    rw [(take_eq w le s).mp hs] at union
    have total := (mem_partitions.mp s.property).1
    rw [← union, Multiset.sum_add] at total
    refine ⟨by omega, ?_⟩
    by_cases h : s.val.filter (fun x => ¬x ≤ w.length) = 0
    · left
      simpa only [h, Multiset.sum_zero, add_zero] using total
    · obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero h
      have := (Multiset.mem_filter.mp hx).2
      have := Multiset.le_sum_of_mem hx
      right
      omega
  · rintro ⟨fit,h⟩
    obtain ⟨v,mass,large⟩ : ∃ v : Multiset ℕ, v.sum = n - p.sum ∧ ∀ x ∈ v, w.length < x := by
      rcases h with h | h
      · exact ⟨0,by simp [p,h], by simp⟩
      · exact ⟨{n - p.sum},by simp, by simpa [p]⟩
    have mem : p + v ∈ partitions n := by
      refine mem_partitions.mpr ⟨by rw [Multiset.sum_add, mass, Nat.add_sub_of_le fit], ?_⟩
      intro x hx
      rcases Multiset.mem_add.mp hx with h | h
      · exact (bounds w h).1
      · exact Nat.zero_lt_of_lt (large x h)
    refine ⟨⟨p+v,mem⟩, (take_eq w le _).mpr ?_⟩
    change (p+v).filter (· ≤ w.length) = p
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun _ hx => (bounds w hx).2),
      Multiset.filter_eq_nil.mpr (fun x hx => not_le_of_gt (large x hx)), add_zero]

end typePrefix

/-- The semantic prefix test for a join vertex uses only the remaining size. -/
theorem column_valid (hn : 0 < n) (y : Tuple n β) (w : List (Fin (n+1))) :
    (columnWords hn β).valid y w ↔ w.length < n ∧ (typePrefix w).sum ≤ n ∧
      ((typePrefix w).sum = n ∨ w.length < n - (typePrefix w).sum) := by
  have root : w = [] → (typePrefix w).sum ≤ n ∧
      ((typePrefix w).sum = n ∨ w.length < n - (typePrefix w).sum) := by
    rintro rfl
    simp [typePrefix,hn]
  constructor
  · rintro ⟨h,rfl|⟨⟨s,x⟩,hs⟩⟩
    · exact ⟨hn, root rfl⟩
    · exact ⟨by omega, (typePrefix.feasible w (by omega)).mp ⟨s,(Prod.mk.inj hs).2⟩⟩
  · rintro ⟨h,fit⟩
    obtain ⟨s,hs⟩ := (typePrefix.feasible w h.le).mpr fit
    exact ⟨by omega,Or.inr ⟨(s,y),Prod.ext rfl hs⟩⟩

variable [Fintype β] [DecidableEq β] [CommRing A]

/-- Lemma 10.1 in edge coordinates. The two factorial quotients are in
`Types.prescribed` and `Types.companions`, before the cast. -/
theorem Factors.column_value (F : Factors n β A) (hn : 0 < n) (y : Tuple n β)
    (w : List (Fin (n+1))) (le : w.length ≤ n) :
    (columnWords hn β).value F.cell y w =
      F.kernelDet y * (if (typePrefix w).sum ≤ n then
        (prescribed n (n-(typePrefix w).sum) (typePrefix w) : A) *
          cycleProduct (F.cycle y) (typePrefix w) *
          U (F.cycle y) w.length (n-(typePrefix w).sum) else 0) := by
  rw [← prefix_sum (F.cycle y) n (fun _ hx => (typePrefix.bounds w hx).1)
    (fun _ hx => (typePrefix.bounds w hx).2), sum_filter, ← sum_coe_sort, mul_sum]
  simp only [Words.value, Words.tag, columnWords, grouped, sum_filter, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and, Fintype.sum_ite_eq', F.cell_separated, typePrefix.take_eq w le,
    mul_ite, mul_zero]
  exact sum_congr rfl fun _ _ => if_congr Iff.rfl (mul_left_comm _ _ _) rfl

end GraphCounting.Wilf.LocalDivision.Unrestricted
