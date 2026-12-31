module

public import GraphCounting.Wilf.DegreeGridEdge
public import GraphCounting.Wilf.DegreeOrbitOrderTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search

/-! # Reading a grid prefix along the cycles

Use the least vertex of each cycle to locate its first grid entry.
Every further visit must give the same value. A prefix leaves all
cycles whose first label is beyond its end at their degree tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

/-- The minimum label is the greatest lower bound of the first n
iterates, which already visit the entire cycle. -/
def gridFirst (n : ℕ) (h : Header) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun j => (List.range n).all fun t =>
    decide (j ≤ (orbitStep n h)^[t] i)) n

def gridArrow (n : ℕ) (h : Header) (u : List ℕ) (i : ℕ) : Bool × ℕ :=
  let j := gridFirst n h i
  (decide (j < u.length),u.getD j 0)

def gridConsistent (n q : ℕ) (h : Header) (u : List ℕ) : Bool :=
  decide (u.length ≤ n) && (List.range u.length).all fun i =>
    decide (u.getD i 0 < q) && decide ((gridArrow n h u i).2 = u.getD i 0)

section Cycles

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} (c : Cycles σ)

noncomputable def firstVertex := (vertices c).min' ⟨_,out_mem_vertices c⟩

theorem firstVertex_class : classOf σ (firstVertex c) = c :=
  (mem_vertices c _).mp (Finset.min'_mem _ _)

theorem firstVertex_le {i : Fin n} (same : classOf σ i = c) : firstVertex c ≤ i :=
  Finset.min'_le _ _ ((mem_vertices c i).mpr same)

theorem firstVertex_lt_iff (d : ℕ) :
    (firstVertex c).val < d ↔ c ∈ Table.chosen σ d := by
  rw [Table.mem_chosen]
  refine ⟨fun lt => ⟨_,lt,firstVertex_class c⟩,?_⟩
  rintro ⟨i,lt,same⟩
  exact lt_of_le_of_lt (firstVertex_le c same) lt

end Cycles

variable {n q : ℕ} (b : Table.Sides n)

theorem gridFirst_eq (i : Fin n) :
    gridFirst n (header b) i.val = (firstVertex (classOf (Table.rep b.1) i)).val := by
  let c := classOf (Table.rep b.1) i
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(firstVertex c).isLt.le,fun _ => ?_,?_⟩
  · simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,orbitPower_eq]
    intro t _
    exact firstVertex_le c (classOf_pow _ _ _)
  · intro j lt _
    have visit := (isCycleOn_vertices c).exists_pow_eq ((mem_vertices c i).mpr rfl)
      ((mem_vertices c _).mpr (firstVertex_class c))
    obtain ⟨t,small,eq⟩ := visit
    have le : (vertices c).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    intro lower
    have one := List.all_eq_true.mp lower t (List.mem_range.mpr (small.trans_le le))
    rw [decide_eq_true_eq,orbitPower_eq,eq] at one
    exact lt.not_ge one

theorem gridArrow_eq (x : Table.GridAt q b) (d : ℕ) (i : Fin n) :
    let u := (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).take d
    let c := classOf (Table.rep b.1) i
    let result := gridArrow n (header b) u i.val
    (result.1 = true ↔ c ∈ Table.chosen (Table.rep b.1) d) ∧
      (c ∈ Table.chosen (Table.rep b.1) d → result.2 = (x c).val) := by
  let c := classOf (Table.rep b.1) i
  let u := (Table.cycleWord (Table.rep b.1) (fun j => (x j).val)).take d
  have chosen : (firstVertex c).val < u.length ↔ c ∈ Table.chosen (Table.rep b.1) d := by
    rw [← firstVertex_lt_iff]
    simp only [u,Table.cycleWord,List.length_take,List.length_ofFn,lt_min_iff,
      (firstVertex c).isLt,and_true]
  simp only [gridArrow,gridFirst_eq,decide_eq_true_eq]
  refine ⟨chosen,fun mem => ?_⟩
  rw [List.getD_eq_getElem _ _ (chosen.mpr mem)]
  simp only [u,Table.cycleWord,List.getElem_take,List.getElem_ofFn,
    Function.comp_apply,Fin.eta,firstVertex_class,c]

variable [NeZero q]

theorem gridConsistent_take (x : Table.GridAt q b) (d : ℕ) :
    gridConsistent n q (header b)
      ((Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).take d) = true := by
  let u := (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).take d
  have len : u.length = min d n := by simp [u,Table.cycleWord]
  simp only [gridConsistent,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨len.trans_le (min_le_right _ _),fun j hj => ?_⟩
  obtain ⟨hd,hn⟩ := lt_min_iff.mp (lt_of_lt_of_eq hj len)
  let i : Fin n := ⟨j,hn⟩
  have same : u.getD j 0 = (x (classOf (Table.rep b.1) i)).val := by
    rw [List.getD_eq_getElem _ _ hj]
    simp only [Table.cycleWord,List.getElem_take,List.getElem_ofFn,Function.comp_apply]
    rfl
  rw [same]
  exact ⟨ZMod.val_lt _,(gridArrow_eq b x d i).2
    ((Table.mem_chosen _ _ _).mpr ⟨i,hd,rfl⟩)⟩

/-- Every accepted prefix extends to a full assignment. Unseen cycles
can be given the default value zero. -/
theorem gridConsistent_iff (u : List ℕ) :
    gridConsistent n q (header b) u = true ↔ ∃ x : Table.GridAt q b,
      (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).take u.length = u := by
  constructor
  · simp only [gridConsistent,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    rintro ⟨len,ok⟩
    let x : Table.GridAt q b := fun c => (u.getD (firstVertex c).val 0 : ZMod q)
    refine ⟨x,List.ext_getElem (by simp [Table.cycleWord,min_eq_left len]) ?_⟩
    intro j _ hj
    let i : Fin n := ⟨j,hj.trans_le len⟩
    obtain ⟨small,same⟩ := ok j hj
    change (gridArrow n (header b) u i.val).2 = _ at same
    rw [gridArrow,gridFirst_eq] at same
    change u.getD (firstVertex (classOf (Table.rep b.1) i)).val 0 = _ at same
    simp only [Table.cycleWord,List.getElem_take,List.getElem_ofFn,Function.comp_apply]
    change (x (classOf (Table.rep b.1) i)).val = _
    rw [show x (classOf (Table.rep b.1) i) = (u.getD j 0 : ZMod q) from
      congrArg Nat.cast same,ZMod.val_natCast,Nat.mod_eq_of_lt small,List.getD_eq_getElem _ _ hj]
  · rintro ⟨x,eq⟩
    exact eq ▸ gridConsistent_take b x u.length

/-- The corresponding test directly on an incident word of the grid tree. -/
theorem gridConsistent_map_iff (u : List (ZMod q)) :
    gridConsistent n q (header b) (u.map ZMod.val) = true ↔
      ∃ x : Table.GridAt q b, (Table.cycleWord (Table.rep b.1) x).take u.length = u := by
  rw [gridConsistent_iff,List.length_map]
  apply exists_congr
  intro x
  have letters : Table.cycleWord (Table.rep b.1) (fun c => (x c).val) =
      (Table.cycleWord (Table.rep b.1) x).map ZMod.val := by
    rw [Table.cycleWord,Table.cycleWord,List.map_ofFn]
    rfl
  rw [letters,← List.map_take,(List.map_injective_iff.mpr (ZMod.val_injective q)).eq_iff]

section Time

variable {X : Type} {src : X ↪ List Bool}
    {n q i : X → ℕ} {h : X → Header} {u : X → List ℕ}

theorem gridFirst_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => gridFirst (n x) (h x) (i x)) src encUnary := by
  apply findGreatest hn
  simp only [Bool.decide_eq_true]
  apply allWithInput (range.comp (hn.comp (fst src encUnary)))
  have v := fst (encProd src encUnary) encUnary
  have p := v.fst'
  exact unary_le' v.snd' (orbitPower_time (hn.comp p) (hh.comp p) (snd _ encUnary) (hi.comp p))

theorem gridArrow_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hu : ComputableInPolyTime u src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => gridArrow (n x) (h x) (u x) (i x))
      src (encProd encBool encUnary) := by
  have j := gridFirst_time hn hh hi
  exact (unary_lt' j hu.length_list').prod (listGetDWithInput hu j 0)

theorem gridConsistent_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => gridConsistent (n x) (q x) (h x) (u x)) src encBool := by
  apply bool_and' (unary_le' hu.length_list' hn)
  apply allWithInput (range.comp hu.length_list')
  have p := fst src encUnary
  have j := snd src encUnary
  have observed := listGetDWithInput (hu.comp p) j 0
  have read := gridArrow_time (hn.comp p) (hh.comp p) (hu.comp p) j
  exact bool_and' (unary_lt' observed (hq.comp p)) (decide_eq' read.snd' observed)

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
