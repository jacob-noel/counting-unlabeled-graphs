module

public import GraphCounting.Wilf.LocalDivisionEvaluate

/-! # Validating a node description

Read the stage, copy number, root and prefix. Re-encoding those four
data checks every padding field, the total length and the stage tag.
The remaining tests certify exactly the realized prefix vertices.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted.Code

open GraphCounting.Wilf.Membership (mem_partitions)

abbrev Raw := Bool × ℕ × List ℕ × List ℕ

def write (n : ℕ) (b : Raw) :=
  (if b.1 then 1 else 0) :: b.2.2.2.length :: b.2.1 ::
    (b.2.2.1 ++ pad (if b.1 then n else n+1) b.2.2.2)

def parse (n : ℕ) (l : List ℕ) : Raw :=
  let column := decide (l.getD 0 0 = 1)
  let k := if column then n+1 else n
  let data := l.drop 3
  (column, l.getD 2 0, data.take k, (data.drop k).take (l.getD 1 0))

def inRange (m : ℕ) (l : List ℕ) := l.all fun a => decide (a < m)

def check (n h : ℕ) (b : Raw) :=
  let root := b.2.2.1
  let u := b.2.2.2
  if b.1 then
    decide (root.length = n+1) && inRange h root && inRange (n+1) u && Column.valid n u
  else
    decide (root.length = n) && decide ((Column.parts root).sum = n) &&
      decide (u.length ≤ n) && inRange h u

def legal (n h : ℕ) (l : List ℕ) :=
  decide (write n (parse n l) = l) && check n h (parse n l)

variable {n h : ℕ} {β : Type} (e : β ≃ Fin h)

def raw (i : ℕ) : Address n β → Raw
  | .inl (s,u) => (false,i,List.ofFn (fun k => (multiplicity s k).val),u.map (grid e))
  | .inr (y,u) => (true,i,List.ofFn (fun k => grid e (y k)),u.map Fin.val)

theorem write_raw (i : ℕ) (z : Address n β) :
    write n (raw e i z) = fields e i z := by
  cases z <;> simp [fields, write, raw]

theorem parse_fields (i : ℕ) (z : Address n β) :
    parse n (fields e i z) = raw e i z := by
  have split (a u : List ℕ) (k : ℕ) :
      (a ++ pad k u).take a.length = a ∧ (a ++ pad k u).drop a.length = pad k u ∧
        (pad k u).take u.length = u :=
    ⟨List.take_left,List.drop_left,List.take_left⟩
  rw [← write_raw]
  rcases z with ⟨s,u⟩ | ⟨y,u⟩
  · have h := split (List.ofFn (fun k => (multiplicity s k).val)) (u.map (grid e)) (n+1)
    rw [List.length_ofFn,List.length_map] at h
    simp [raw, write, parse, List.getD_eq_getElem?_getD, h.1, h.2.1, h.2.2]
  · have h := split (List.ofFn (fun k => grid e (y k))) (u.map Fin.val) n
    rw [List.length_ofFn,List.length_map] at h
    simp [raw, write, parse, List.getD_eq_getElem?_getD, h.2.2]

theorem inRange_map {m : ℕ} (f : β → Fin m) (u : List β) :
    inRange m (u.map fun y => (f y).val) = true := by
  simp only [inRange, List.all_eq_true, List.mem_map, decide_eq_true_eq]
  rintro _ ⟨y,_,rfl⟩
  exact (f y).isLt

theorem inRange_tuple (y : Tuple n β) :
    inRange h (List.ofFn (fun i => grid e (y i))) = true := by
  simpa only [List.map_ofFn, Function.comp_def, grid] using
    inRange_map e (List.ofFn y)

theorem check_raw (hn : 0 < n) (i : ℕ) (z : Address n β) (hz : valid hn z) :
    check n h (raw e i z) = true := by
  rcases z with ⟨s,u⟩ | ⟨y,u⟩
  · have mass := congrArg Multiset.sum (Data.parts_of_shape s)
    rw [Multiset.sum_coe, (mem_partitions.mp s.property).1] at mass
    have len : u.length ≤ n := hz.1
    simp only [raw, check, Bool.false_eq_true, ite_false, List.length_ofFn, mass, List.length_map,
      decide_true, Bool.true_and, decide_eq_true len]
    exact inRange_map e u
  · have ok := (Column.valid_eq hn y u).mpr hz
    simp only [raw, check, ite_true, List.length_ofFn, decide_true, inRange_tuple, ok,
      Bool.true_and, Bool.and_true]
    exact inRange_map id u

theorem legal_fields (hn : 0 < n) (i : ℕ) (z : Address n β) (hz : valid hn z) :
    legal n h (fields e i z) = true := by
  rw [legal, parse_fields, write_raw, check_raw e hn i z hz]
  simp

private theorem from_range (l : List ℕ) (ok : inRange h l = true) :
    ∃ u : List β, u.map (grid e) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons k l ih =>
    obtain ⟨lt,hl⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,rfl⟩ := ih hl
    exact ⟨e.symm ⟨k,of_decide_eq_true lt⟩ :: u, by simp [grid]⟩

private theorem tuple_of_length (l : List β) (len : l.length = n) :
    ∃ f : Fin n → β, List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

private theorem row_valid [Nonempty β] (s : Shape n) (u : List β) (le : u.length ≤ n) :
    (rowWords n β).valid s u := by
  obtain ⟨b⟩ := ‹Nonempty β›
  obtain ⟨y,hy⟩ := tuple_of_length (n := n+1) (u ++ List.replicate (n+1-u.length) b)
    (by rw [List.length_append, List.length_replicate]; omega)
  refine ⟨le, Or.inr ⟨(s,y), Prod.ext rfl ?_⟩⟩
  change (List.ofFn y).take u.length = u
  rw [hy, List.take_left]

private theorem shape_of_counts (w : List ℕ) (len : w.length = n)
    (mass : (Column.parts w).sum = n) :
    ∃ s : Shape n, List.ofFn (fun k => (multiplicity s k).val) = w := by
  have pos (x : ℕ) (hx : x ∈ Column.parts w) : 0 < x := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hi).2]
    exact Nat.succ_pos _
  let s : Shape n := ⟨Column.parts w, mem_partitions.mpr ⟨mass,pos⟩⟩
  refine ⟨s,List.ext_getElem (by simp [len]) ?_⟩
  intro i _ hi
  rw [List.getElem_ofFn]
  change (Column.parts w : Multiset ℕ).count (i+1) = w[i]
  rw [Multiset.coe_count]
  have count (k : ℕ) :
      ((List.range k).flatMap fun r => List.replicate (w.getD r 0) (r+1)).count (i+1) =
        if i < k then w.getD i 0 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.count_append, ih]
      by_cases h : i = k
      · subst k; simp
      · simp [List.count_replicate, Ne.symm h, show i < k+1 ↔ i < k by omega]
  rw [Column.parts, count, ite_eq_left hi, List.getD_eq_getElem _ _ hi]

theorem checked_raw [Nonempty β] (hn : 0 < n) (b : Raw) (ok : check n h b = true) :
    ∃ z : Address n β, valid hn z ∧ raw e b.2.1 z = b := by
  rcases b with ⟨tag,k,root,w⟩
  cases tag
  · simp only [check,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨len,mass⟩,le⟩,a⟩ := ok
    obtain ⟨s,rfl⟩ := shape_of_counts root len mass
    obtain ⟨u,rfl⟩ := from_range e w a
    rw [List.length_map] at le
    exact ⟨.inl (s,u), row_valid s u le, rfl⟩
  · simp only [check,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨len,b⟩,a⟩,ok⟩ := ok
    obtain ⟨v,rfl⟩ := from_range e root b
    rw [List.length_map] at len
    obtain ⟨y,rfl⟩ := tuple_of_length v len
    obtain ⟨u,rfl⟩ := from_range (Equiv.refl (Fin (n+1))) w a
    refine ⟨.inr (y,u),(Column.valid_eq hn y u).mp ok,?_⟩
    simp only [raw, List.map_ofFn, Function.comp_def, grid]
    rfl

end GraphCounting.Wilf.LocalDivision.Unrestricted.Code
