module

public import GraphCounting.Wilf.DegreeStripData

/-! # Exact strip counts at a prescribed prefix

A table needs only the positions of its own stars. Their internal order
does not affect the row occupancies. The position in the whole word,
on the other hand, determines whether a star has already been assigned.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost
open scoped Classical

attribute [local instance] slotOrder

section Positions

variable {ι : Type} [Fintype ι] {a : ℕ} {js w : List ℕ}
    {idx : ι → ℕ} {fixed : ι → Prop} {which : ι → Fin a}

def Indexed (js : List ℕ) (idx : ι → ℕ) :=
  js.Perm ((univ : Finset ι).toList.map idx)

theorem Indexed.length_filter (h : Indexed js idx) (f : ℕ → Bool) :
    (js.filter f).length = #{v | f (idx v)} := by
  rw [(List.Perm.filter f h).length_eq,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_toList _).filter _),List.toFinset_filter,
    toList_toFinset]
  rfl

theorem Indexed.free_eq (h : Indexed js idx) (assigned : ∀ x, fixed x ↔ idx x < w.length) :
    free js w = Fintype.card {v // ¬fixed v} := by
  rw [free,h.length_filter,Fintype.card_subtype]
  exact congrArg card (filter_congr fun x _ => by simp [assigned])

theorem Indexed.used_eq (h : Indexed js idx) (assigned : ∀ x, fixed x ↔ idx x < w.length)
    (values : ∀ x, fixed x → w.getD (idx x) 0 = (which x).val) (i : Fin a) :
    used js w i.val = hits (fun x : {v // fixed v} => which x.val) i := by
  rw [used,h.length_filter,hits,← Fintype.card_subtype (fun x : {v // fixed v} => which x.val = i)]
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter fixed (fun v => which v = i)),
    Fintype.card_subtype]
  apply congrArg card
  apply filter_congr
  intro x _
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← assigned]
  exact and_congr_right fun hx => by rw [values x hx,Fin.val_inj]

end Positions

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {P : Pattern side a} {I : Finset (Block side a)}

abbrev LaterBlock (I : Finset (Block side a)) := {B // B ∉ I}

def index (v : Slot P I) : ℕ := (slots P I).idxOf v

theorem index_lt (v : Slot P I) : index v < (slots P I).length :=
  List.idxOf_lt_length_of_mem (by simp [slots])

theorem index_get (v : Slot P I) : (slots P I)[index v]'(index_lt v) = v :=
  List.getElem_idxOf (index_lt v)

theorem index_inj : Function.Injective (index (P := P) (I := I)) := by
  intro u v h
  exact (index_get u).symm.trans (by simp only [h,index_get])

theorem index_le (u v : Slot P I) : index u ≤ index v ↔ u ≤ v := by
  have mono (x y : Slot P I) (h : index x < index y) : x < y := by
    let i : Fin (slots P I).length := ⟨index x,index_lt x⟩
    let j : Fin (slots P I).length := ⟨index y,index_lt y⟩
    have sorted : (slots P I).Pairwise (· < ·) := (sortedLT_sort _).pairwise
    have rel := sorted.rel_get_of_lt (a := i) (b := j) h
    simpa only [i,j,List.get_eq_getElem,index_get] using rel
  constructor
  · intro h
    rcases h.eq_or_lt with e | lt
    · exact le_of_eq (index_inj e)
    exact (mono u v lt).le
  · exact fun h => le_of_not_gt fun gt => (mono v u gt).not_ge h

structure Describes (P : Pattern side a) (B : LaterBlock I) (s : StripData) : Prop where
  stars : Indexed s.1 (fun v : Stars P B.val => index (P := P) (I := I) ⟨B,v⟩)
  size : s.2.length = a
  rows : ∀ i : Fin a, s.2.getD i.val (false,0) = (B.val.1,baseMarks P (row B.val i))

theorem Describes.completions_eq {B : LaterBlock I} {s : StripData} (h : Describes P B s)
    {bits : List Bool} (len : bits.length = n) {w : List ℕ}
    {fixed : Slot P I → Prop} {which : Slot P I → Fin a}
    (assigned : ∀ x, fixed x ↔ index x < w.length)
    (values : ∀ x, fixed x → w.getD (index x) 0 = (which x).val) :
    completions bits s w = blockCount (rowTest (allowedSet bits) P B.val)
      (fun v => fixed ⟨B,v⟩) (fun v => which ⟨B,v⟩) := by
  let fixed' := fun v : Stars P B.val => fixed ⟨B,v⟩
  let which' := fun v : Stars P B.val => which ⟨B,v⟩
  have eq := h.stars.free_eq (fixed := fixed') (fun v => assigned ⟨B,v⟩)
  have read := h.stars.used_eq (fixed := fixed') (which := which')
    (fun v => assigned ⟨B,v⟩) (fun v => values ⟨B,v⟩)
  unfold completions blockCount
  rw [eq]
  apply DP.count_eq
  · simp only [tests,List.length_map,List.length_range,h.size]
  intro i j hj
  rw [tests_get _ _ _ (h.size.symm ▸ i.isLt) (hj.trans_eq eq.symm),h.rows,read,allowed_iff]
  simp only [rowTest,shifted,degreeAt,len,(on_side B.val i).2]
  rfl

variable {bits : List Bool} {ids : List ℕ} {data : ℕ → StripData}

/-- The list of strip tables is indexed by exactly the blocks outside the reserve. -/
structure Catalog (P : Pattern side a) (I : Finset (Block side a))
    (ids : List ℕ) (data : ℕ → StripData) where
  distinct : ids.Nodup
  number : LaterBlock I ≃ {j // j ∈ ids}
  entry : ∀ B, Describes P B (data (number B).val)

theorem Catalog.count_eq (c : Catalog P I ids data) (len : bits.length = n)
    {w : List ℕ} {fixed : Slot P I → Prop} {which : Slot P I → Fin a}
    (assigned : ∀ x, fixed x ↔ index x < w.length)
    (values : ∀ x, fixed x → w.getD (index x) 0 = (which x).val) :
    count bits (ids.map data) w = prefixCount (allowedSet bits) fixed which := by
  rw [count,List.map_map,← List.prod_toFinset _ c.distinct,prefixCount]
  symm
  refine prod_bij (fun B _ => (c.number B).val)
    (fun B _ => List.mem_toFinset.mpr (c.number B).property)
    (fun _ _ _ _ e => c.number.injective (Subtype.ext e)) ?_ ?_
  · intro j hj
    obtain ⟨B,e⟩ := c.number.surjective ⟨j,List.mem_toFinset.mp hj⟩
    exact ⟨B,mem_univ _,congrArg Subtype.val e⟩
  · exact fun B _ => ((c.entry B).completions_eq len assigned values).symm

theorem letters_get {S : Finset ℕ} (l : Later S P I) (u : Slot P I) :
    (letters l).getD (index u) 0 = (word l u).val := by
  rw [List.getD_eq_getElem _ _ (by simpa only [letters,List.length_map] using index_lt u)]
  simp only [letters,List.getElem_map,index_get]

theorem Catalog.counts (c : Catalog P I ids data) (len : bits.length = n) :
    Counts (allowedSet bits) P I (count bits (ids.map data)) := by
  intro l v i
  let pre := (letters l).take (index v)
  have size : pre.length = index v := by
    simp only [pre,List.length_take,letters,List.length_map,min_eq_left (index_lt v).le]
  apply c.count_eq len
  · intro x
    change x ≤ v ↔ index x < (pre ++ [i.val]).length
    rw [List.length_append,size,List.length_singleton,Nat.lt_succ_iff,index_le]
  intro x hx
  change (pre ++ [i.val]).getD (index x) 0 =
    (if x = v then i else word l x).val
  by_cases e : x = v
  · subst x
    rw [List.getD_append_right _ _ _ _ size.le,size,Nat.sub_self,ite_eq_left rfl]
    rfl
  have lt := lt_of_le_of_ne ((index_le x v).mpr hx) (index_inj.ne e)
  rw [ite_eq_right e,List.getD_append _ _ _ _ (lt.trans_eq size.symm),← letters_get l x]
  simp [pre,List.getD_eq_getElem?_getD,lt]

end GraphCounting.Wilf.Degrees.Reserve.Machine
