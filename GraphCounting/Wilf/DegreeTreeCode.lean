module

public import GraphCounting.Wilf.DegreePrefixCount

/-! # The proper prefixes of the pattern tree in Table 11.1

The tree keeps a root for every grid, including those with no retained
leaves. Every other internal vertex is a proper prefix of a retained
word. Reading its depth and first rank recovers exactly those vertices.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip

def treeCode (n a k : ℕ) (h : Header) (u : List ℕ) :=
  prefixCode (countPrefix n a k h) u

def treeRead (n a k : ℕ) (h : Header) (p : ℕ × ℕ) : Bool × List ℕ :=
  let y := readPrefix (countPrefix n a k h) (4+a*a) (2*n.choose 2+1) p
  (decide (p.1 ≤ 2*n.choose 2) && y.1,y.2)

open scoped Classical

variable {n a h : ℕ} (b : Table.Sides n) (ha : 0 < a) (k : ℕ) (x : Table.GridAt h b)

/-- At a fixed grid, the leaves of the tree range over all retained
patterns for these sides. Coding the letters preserves prefix equality. -/
theorem patternTree_valid_iff (u : List (Letter a)) :
    (Table.patternTree n ha k h).valid ⟨b,x⟩ u ↔
      u.length ≤ 2*n.choose 2 ∧ (u = [] ∨ 0 < countPrefix n a k (header b) (u.map letterCode)) := by
  rw [LocalDivision.Words.valid,countPrefix_eq b ha,prefixCountAt,languageCount_pos]
  apply and_congr_right'
  apply or_congr Iff.rfl
  simp only [List.length_map,retainedWord,← List.map_take,
    (List.map_injective_iff.mpr letterCode_injective).eq_iff]
  constructor
  · rintro ⟨⟨c,P,y⟩,eq⟩
    have root : (⟨c,y⟩ : Table.EmptyAt n h) = ⟨b,x⟩ := (Prod.mk.inj eq).1
    cases root
    exact ⟨P,(Prod.mk.inj eq).2⟩
  · rintro ⟨P,eq⟩
    exact ⟨⟨b,P,x⟩,Prod.ext rfl eq⟩

include ha in
private theorem read_numeric (p : ℕ × ℕ) (w : List ℕ) :
    treeRead n a k (header b) p = (true,w) ↔
      w.length ≤ 2*n.choose 2 ∧ (w = [] ∨ 0 < countPrefix n a k (header b) w) ∧
        treeCode n a k (header b) w = p := by
  have laws : PrefixRanks (countPrefix n a k (header b)) (4+a*a) (2*n.choose 2+1) := by
    rw [countPrefix_eq b ha]
    exact retained_ranks b ha k
  rw [treeRead,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq,and_assoc,
    ← Prod.mk.injEq,readPrefix_iff laws,treeCode]
  exact and_congr_left fun ⟨_,eq⟩ => by rw [← eq]; rfl

theorem treeRead_iff (p : ℕ × ℕ) (output : List ℕ) :
    treeRead n a k (header b) p = (true,output) ↔
      ∃ u : List (Letter a), (Table.patternTree n ha k h).valid ⟨b,x⟩ u ∧
        u.map letterCode = output ∧ treeCode n a k (header b) (u.map letterCode) = p := by
  rw [read_numeric b ha k]
  constructor
  · rintro ⟨bound,ok,eq⟩
    rcases ok with rfl | pos
    · exact ⟨[],⟨bound,Or.inl rfl⟩,rfl,eq⟩
    have witness := pos
    rw [countPrefix_eq b ha,prefixCountAt,languageCount_pos] at witness
    obtain ⟨P,same⟩ := witness
    let u := (patternWord ha P.val).take output.length
    have code : u.map letterCode = output := by
      rw [List.map_take]
      exact same
    have len : u.length = output.length := by rw [← code,List.length_map]
    refine ⟨u,(patternTree_valid_iff b ha k x u).mpr ⟨len.trans_le bound,Or.inr ?_⟩,code,?_⟩
    · rwa [code]
    · rwa [code]
  · rintro ⟨u,valid,rfl,eq⟩
    obtain ⟨bound,ok⟩ := (patternTree_valid_iff b ha k x u).mp valid
    rw [List.length_map]
    exact ⟨bound,ok.imp_left (fun e => by rw [e,List.map_nil]),eq⟩

/-- Zero is the entire rank field at the empty root, even if the
number of retained patterns is zero or one. -/
theorem treeCode_width {u : List (Letter a)}
    (valid : (Table.patternTree n ha k h).valid ⟨b,x⟩ u) :
    (treeCode n a k (header b) (u.map letterCode)).2.size ≤
      (Fintype.card (Table.Retained a k b) - 1).size := by
  apply Nat.size_le_size
  rcases ((patternTree_valid_iff b ha k x u).mp valid).2 with rfl | pos
  · rw [treeCode,List.map_nil,prefixCode_nil]
    exact Nat.zero_le _
  · rw [treeCode,countPrefix_eq b ha]
    rw [countPrefix_eq b ha] at pos
    have lt := ((retained_ranks b ha k) _ pos).2.1
    rw [prefixCountAt_empty] at lt
    exact Nat.le_sub_one_of_lt lt

end GraphCounting.Wilf.Degrees.Reserve.Machine
