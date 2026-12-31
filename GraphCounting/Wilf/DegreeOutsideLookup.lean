module

public import GraphCounting.Wilf.DegreePatternParts
public import GraphCounting.Wilf.DegreeOutsideKeys
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Recovering the outside edges of a complete pattern

After the columns comes one bit per outside orbit, in order of its
least pair. Rotate both endpoints together and try the resulting
unordered keys. Among these keys only the first pair of that orbit
can occur in the list.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def outsideAt (keys suffix : List ℕ) (key : ℕ) : Bool :=
  let t := keys.idxOf key
  decide (t < keys.length ∧ piece suffix 1 t = [1])

def recoverOutside (n a : ℕ) (h : Header) (u : List ℕ) (i j : ℕ) : Bool :=
  let keys := outsideKeys n a h
  let suffix := u.drop ((columnKeys n a h).length * (a+1))
  (List.range (n*n)).any fun t =>
    let step := (orbitStep n h)^[t]
    outsideAt keys suffix (pairIndex n (step i) (step j))

section Correctness

open scoped Classical

variable {n a : ℕ} {σ : Equiv.Perm (Fin n)}

private theorem owns_sorted {o : PairOrbit σ} {i j : Fin n} (lt : i < j)
    (eq : orbitCode o = i.val*n + j.val) : o = pairClass σ i j lt.ne := by
  obtain ⟨u,v,_,same,left,right⟩ := orbitCode_endpoints o
  rw [eq,Nat.mul_comm i.val,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),
    Nat.div_eq_of_lt j.isLt,add_zero] at left
  rw [eq,Nat.mul_comm i.val,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt] at right
  cases Fin.ext left
  cases Fin.ext right
  exact same.symm

/-- Sorting can reverse the two endpoints, both on the way to the
first pair and on the way back. -/
private theorem reaches_code {i j : Fin n} (ne : i ≠ j) (o : PairOrbit σ) :
    (∃ t < n*n, orbitCode o = pairIndex n ((σ ^ t) i).val ((σ ^ t) j).val) ↔
      o = pairClass σ i j ne := by
  constructor
  · rintro ⟨t,_,eq⟩
    have diff := (σ ^ t).injective.ne ne
    have rotated := (pairClass_eq_iff (σ := σ) ne diff).mpr ⟨t,.inl ⟨rfl,rfl⟩⟩
    rw [rotated]
    rcases lt_or_gt_of_ne diff with lt | gt
    · rw [pairIndex_of_lt lt] at eq
      exact owns_sorted lt eq
    · rw [pairIndex_swap,pairIndex_of_lt gt] at eq
      rw [pairClass_swap σ _ _ diff]
      exact owns_sorted gt eq
  · intro same
    obtain ⟨v,w,lt,first,code⟩ := orbitCode_spec o
    obtain ⟨t,h⟩ := (pairClass_eq_iff ne lt.ne).mp (same.symm.trans first.symm)
    obtain ⟨r,small,hi,hj⟩ := short_rotation σ i j t
    refine ⟨r,small,?_⟩
    rw [hi,hj]
    rcases h with ⟨x,y⟩ | ⟨x,y⟩
    · rwa [x,y,pairIndex_of_lt lt]
    · rwa [x,y,pairIndex_swap,pairIndex_of_lt lt]

variable (b : Table.Sides n) (ha : 0 < a) (P : Pattern b.2 a)

/-- In a complete word all outside positions precede the padding. -/
private theorem full_bit (o : Outside b.2 a) :
    piece ((numericWord b ha P).drop ((orderedColumns b.2 ha).length * (a+1))) 1
      ((orderedOutside b.2 a).idxOf o) = [if P.2 o then 1 else 0] := by
  have ok := ((word_parts_iff b ha P (numericWord b ha P)).mp List.take_length).2.1 o
  have room := (slotList_length (side := b.2) ha).trans_le (length_bound ha)
  simp only [slotList,List.length_append,List.length_map,List.length_flatMap,
    List.length_ofFn,List.map_const',List.sum_replicate,smul_eq_mul] at room
  have pos := List.idxOf_lt_length_of_mem (show o ∈ orderedOutside b.2 a from mem_inKeyOrder _ _)
  rw [ok.piece_eq rfl]
  apply List.take_of_length_le
  rw [List.length_drop,numericWord_length,List.length_singleton,Nat.mul_one]
  omega

private theorem outsideAt_iff (key : ℕ) :
    outsideAt (outsideKeys n a (header b))
      ((numericWord b ha P).drop ((columnKeys n a (header b)).length * (a+1))) key = true ↔
        ∃ o : Outside b.2 a, orbitCode o.val = key ∧ P.2 o := by
  let code := fun o : Outside b.2 a => orbitCode o.val
  have inj : Function.Injective code := orbitCode_injective.comp Subtype.val_injective
  have keys : outsideKeys n a (header b) = (orderedOutside b.2 a).map code := by
    rw [outsideKeys_eq,orderedOutside,map_inKeyOrder]
  have cols : columnKeys n a (header b) = (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  rw [outsideAt,decide_eq_true_eq,List.idxOf_lt_length_iff,keys,List.mem_map,cols,List.length_map]
  constructor
  · rintro ⟨⟨o,_,rfl⟩,bit⟩
    rw [index_map inj,full_bit] at bit
    exact ⟨o,rfl,by simpa using bit⟩
  · rintro ⟨o,rfl,bit⟩
    refine ⟨⟨o,mem_inKeyOrder _ _,rfl⟩,?_⟩
    rw [index_map inj,full_bit,ite_eq_left bit]

theorem recoverOutside_iff {i j : Fin n} (ne : i ≠ j) :
    recoverOutside n a (header b) (numericWord b ha P) i.val j.val = true ↔
      ∃ o : Outside b.2 a, o.val = pairClass (Table.rep b.1) i j ne ∧ P.2 o := by
  simp only [recoverOutside,List.any_eq_true,List.mem_range,orbitPower_eq,outsideAt_iff]
  constructor
  · rintro ⟨t,small,o,hit,bit⟩
    exact ⟨o,(reaches_code ne o.val).mp ⟨t,small,hit⟩,bit⟩
  · rintro ⟨o,same,bit⟩
    obtain ⟨t,small,hit⟩ := (reaches_code ne o.val).mpr same
    exact ⟨t,small,o,hit,bit⟩

end Correctness

variable {X : Type} {src : X ↪ List Bool} {n a i j key : X → ℕ}
    {h : X → Header} {u keys suffix : X → List ℕ}

theorem outsideAt_time (hkeys : ComputableInPolyTime keys src (encList encUnary))
    (hs : ComputableInPolyTime suffix src (encList encUnary))
    (hk : ComputableInPolyTime key src encUnary) :
    ComputableInPolyTime (fun x => outsideAt (keys x) (suffix x) (key x)) src encBool := by
  have t := idxOfWithInput hkeys hk
  have bit := listTakeWithInput (listDropWithInput hs (unary_mul' t (const 1))) (const 1)
  exact decide_and (unary_lt' t hkeys.length_list') (decide_eq' bit (const [1]))

theorem recoverOutside_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => recoverOutside (n x) (a x) (h x) (u x) (i x) (j x))
      src encBool := by
  have cols := columnKeys_time hn ha hh
  have bits := listDropWithInput hu (unary_mul' cols.length_list' (unary_add' ha (const 1)))
  apply anyWithInput (range.comp (unary_mul' hn hn))
  have p := fst src encUnary
  have x := orbitPower_time (hn.comp p) (hh.comp p) (snd src encUnary) (hi.comp p)
  have y := orbitPower_time (hn.comp p) (hh.comp p) (snd src encUnary) (hj.comp p)
  have code := unary_add' (unary_mul' (unary_min' x y) (hn.comp p)) (unary_max' x y)
  exact outsideAt_time ((outsideKeys_time hn ha hh).comp p) (bits.comp p) code

end GraphCounting.Wilf.Degrees.Reserve.Machine
