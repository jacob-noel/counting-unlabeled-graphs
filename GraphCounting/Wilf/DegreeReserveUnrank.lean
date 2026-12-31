module

public import GraphCounting.Wilf.DegreeReserveRank

/-! # Unranking by strip completion counts

Given a prefix, extend it by the last row whose starting offset
does not exceed the residual rank. The suffix bound follows by
injecting later first differences into the current prefix class.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion Insertion.Strip
open scoped Classical

attribute [local instance] slotOrder

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}

def width (S : Finset ℕ) (d : Slot P I → Fin a) (v : Slot P I) (i : Fin a) :=
  prefixCount S (fun w => w ≤ v) (fun w => if w = v then i else d w)

def skip (S : Finset ℕ) (d : Slot P I → Fin a) (v : Slot P I) (j : ℕ) :=
  ∑ i ∈ univ.filter (fun i : Fin a => i.val < j), width S d v i

variable (l : Later S P I)

def contribution (v : Slot P I) := skip S (word l) v (word l v).val

theorem contribution_eq (v : Slot P I) :
    contribution l v = ∑ i : {i : Fin a // i < word l v}, width S (word l) v i.val :=
  sum_subtype (univ.filter (fun i : Fin a => i.val < (word l v).val))
    (p := fun i => i < word l v) (fun i => by simp) (width S (word l) v)

theorem prefixRank_sum : prefixRank l = ∑ v, contribution l v := by
  simp only [prefixRank,contribution_eq,width]

private abbrev Suffix (U : Finset (Slot P I)) :=
  Σ v : U, Σ i : {i : Fin a // i < word l v.val},
    {g : Later S P I // ∀ w, w ≤ v.val → word g w = if w = v.val then i.val else word l w}

private def includeBranch (U : Finset (Slot P I)) : Suffix l U → Branch l
  | ⟨v,i,g⟩ => ⟨v.val,i,g⟩

private theorem suffix_bound (v : Slot P I) (U : Finset (Slot P I))
    (gt : ∀ u ∈ U, v < u) :
    ∑ u ∈ U, contribution l u < width S (word l) v (word l v) := by
  let members := {g : Later S P I // ∀ w, w ≤ v → word g w = word l w}
  let f : Suffix l U → members :=
    fun ⟨u,_,g⟩ => ⟨g.val,fun w hw =>
      (g.property w (hw.trans (gt _ u.property).le)).trans
        (ite_eq_right (hw.trans_lt (gt _ u.property)).ne)⟩
  have inj : Function.Injective f := by
    intro x y eq
    have same := (unique_drop l).1 (a₁ := includeBranch l U x) (a₂ := includeBranch l U y)
      (Subtype.ext (congrArg (fun u : members => u.val) eq))
    rcases x with ⟨⟨u,hu⟩,i,g⟩
    rcases y with ⟨⟨v,hv⟩,j,k⟩
    unfold includeBranch at same
    cases same
    rfl
  have misses : ¬Function.Surjective f := by
    intro full
    obtain ⟨x,eq⟩ := full ⟨l,fun _ _ => rfl⟩
    have lt := (drop l (includeBranch l U x)).property
    have same : (drop l (includeBranch l U x)).val = l := congrArg Subtype.val eq
    exact lt.ne (congrArg (fun w => toLex (word w)) same)
  have left : ∑ u ∈ U, contribution l u = Nat.card (Suffix l U) := by
    rw [← sum_attach U, attach_eq_univ]
    simp only [Suffix,Nat.card_sigma,contribution_eq,width,prefixCount_eq]
  have right : width S (word l) v (word l v) = Nat.card members := by
    rw [width,show (fun w => if w = v then word l v else word l w) = word l by
      funext w; split <;> simp_all only,prefixCount_eq]
  let := Fintype.ofFinite (Suffix l U)
  let := Fintype.ofFinite members
  rw [left,right,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f inj misses

private theorem width_eq (v : Slot P I) (d : Slot P I → Fin a)
    (prev : ∀ w < v, d w = word l w) : width S d v = width S (word l) v := by
  funext i
  rw [width,width,prefixCount_eq,prefixCount_eq]
  congr 1
  exact congrArg Subtype (funext fun g => propext (forall_congr' fun w =>
    forall_congr' fun hw => by
      rcases hw.eq_or_lt with rfl|lt
      · simp
      · rw [prev w lt]))

theorem step_eq (v : Slot P I) (U : Finset (Slot P I))
    (gt : ∀ u ∈ U, v < u) (d : Slot P I → Fin a) (prev : ∀ w < v, d w = word l w) :
    Nat.findGreatest (fun j => skip S d v j ≤ contribution l v + ∑ u ∈ U, contribution l u)
      (a-1) = (word l v).val := by
  have eq : skip S d v = skip S (word l) v := by
    funext j
    rw [skip,skip,width_eq l v d prev]
  rw [eq]
  let t := word l v
  let r := ∑ u ∈ U, contribution l u
  let test := fun j => skip S (word l) v j ≤ contribution l v + r
  have ok : test t.val := Nat.le_add_right _ _
  have le : t.val ≤ a-1 := by omega
  refine le_antisymm ?_ (Nat.le_findGreatest le ok)
  let j := Nat.findGreatest test (a-1)
  change j ≤ t.val
  by_contra! lt
  have h : contribution l v + width S (word l) v t ≤ skip S (word l) v j := by
    have ne : t ∉ univ.filter (fun i : Fin a => i.val < t.val) := by simp
    rw [Nat.add_comm,contribution,skip,skip,← sum_insert ne]
    apply sum_le_sum_of_subset
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_filter.mpr ⟨mem_univ _,lt⟩
    · exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2).trans lt⟩
  exact (suffix_bound l v U gt).not_ge (Nat.le_of_add_le_add_left
    (h.trans (Nat.findGreatest_spec le ok)))

/-- Keep the placed rows and the residual rank. Unvisited slots
are initialized to zero and never consulted by a prefix test. -/
def advance (S : Finset ℕ) (ha : 0 < a) (r : (Slot P I → Fin a) × ℕ)
    (v : Slot P I) : (Slot P I → Fin a) × ℕ :=
  let j := Nat.findGreatest (fun j => skip S r.1 v j ≤ r.2) (a-1)
  let row : Fin a := ⟨j, Nat.lt_of_le_of_lt (Nat.findGreatest_le _) (show a-1 < a by omega)⟩
  (Function.update r.1 v row,r.2 - skip S r.1 v j)

private theorem advance_eq (ha : 0 < a) (v : Slot P I) (U : Finset (Slot P I))
    (gt : ∀ u ∈ U, v < u) (d : Slot P I → Fin a) (prev : ∀ w < v, d w = word l w) :
    advance S ha (d,contribution l v + ∑ u ∈ U, contribution l u) v =
      (Function.update d v (word l v),∑ u ∈ U, contribution l u) := by
  simp only [advance,step_eq l v U gt d prev,Fin.eta]
  simp only [contribution,skip,width_eq l v d prev,
    Nat.add_sub_cancel_left]

private theorem run (ha : 0 < a) (L : List (Slot P I)) (sorted : L.Pairwise (· < ·))
    (d : Slot P I → Fin a) (prev : ∀ w ∉ L, d w = word l w) :
    L.foldl (advance S ha) (d,∑ u ∈ L.toFinset, contribution l u) = (word l,0) := by
  induction L generalizing d with
  | nil =>
    have eq : d = word l := funext fun w => prev w (by simp)
    simp [eq]
  | cons v L ih =>
    obtain ⟨gt,sort⟩ := List.pairwise_cons.mp sorted
    have ne : v ∉ L.toFinset := fun h => (gt v (List.mem_toFinset.mp h)).ne rfl
    have agree (w) (h : w < v) : d w = word l w :=
      prev w fun hw => (List.mem_cons.mp hw).elim h.ne (fun j => h.not_ge (gt w j).le)
    rw [List.toFinset_cons,sum_insert ne,List.foldl_cons,
      advance_eq l ha v L.toFinset (fun w hw => gt w (List.mem_toFinset.mp hw)) d agree]
    apply ih sort
    intro w hw
    by_cases e : w = v
    · simp [e]
    · rw [Function.update_of_ne e,prev _ (by simp [hw,e])]

def unrank (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a))
    (ha : 0 < a) (r : ℕ) : Slot P I → Fin a :=
  ((univ.sort (· ≤ ·)).foldl (advance S ha) (fun _ => ⟨0,ha⟩,r)).1

theorem unrank_rank (ha : 0 < a) :
    unrank S P I ha (rank S P I l).val = word l := by
  have eq := run l ha (univ.sort (· ≤ ·)) (sortedLT_sort _).pairwise (fun _ => ⟨0,ha⟩)
    (fun _ h => by simp at h)
  rw [show (univ.sort (α := Slot P I) (· ≤ ·)).toFinset = univ by ext; simp] at eq
  rw [unrank,rank_eq,prefixRank_sum,eq]

theorem unrank_eq (ha : 0 < a) (j : Fin (Nat.card (Later S P I))) :
    unrank S P I ha j.val = word ((rank S P I).symm j) := by
  obtain ⟨f,rfl⟩ := (rank S P I).surjective j
  rw [Equiv.symm_apply_apply,unrank_rank]

/-- Both directions of this equivalence use only prefix counts. -/
def fromRank (ha : 0 < a) (j : Fin (Nat.card (Later S P I))) : Later S P I :=
  fun B => ⟨fun v => unrank S P I ha j.val ⟨B,v⟩,by
    rw [unrank_eq ha j]
    exact ((rank S P I).symm j B).property⟩

def ranking (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a))
    (ha : 0 < a) : Rank S P I where
  toFun := rank S P I
  invFun := fromRank ha
  left_inv g := word_inj (unrank_rank g ha)
  right_inv j := by
    have eq : fromRank ha j = (rank S P I).symm j := word_inj (unrank_eq ha j)
    rw [eq,Equiv.apply_symm_apply]

end GraphCounting.Wilf.Degrees.Reserve
