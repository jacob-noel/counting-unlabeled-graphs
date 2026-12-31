module

public import GraphCounting.Wilf.DegreePatternRank
public import GraphCounting.Wilf.DegreePatternCut
public import GraphCounting.Wilf.InsertionStripCount

/-! # Counting completions of a word in the pattern tree

A partial word can be read from any completing pattern, including
a pattern above the cost cutoff. The coefficient sum counts just its
retained extensions. Only the depth and the letters already read
affect this number.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip
open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (k : ℕ)

def numericWord (ha : 0 < a) (P : Pattern b.2 a) :=
  (patternWord ha P).map letterCode

theorem numericWord_length (P : Pattern b.2 a) :
    (numericWord b ha P).length = 2*n.choose 2+1 := by
  rw [numericWord,List.length_map,patternWord_length]

theorem numericCut_iff (P Q : Pattern b.2 a) (d : ℕ) :
    (wordCut ha P d).accepts Q ↔
      (numericWord b ha Q).take d = (numericWord b ha P).take d := by
  rw [wordCut_iff,numericWord,numericWord,← List.map_take,← List.map_take,
    (List.map_injective_iff.mpr letterCode_injective).eq_iff]

theorem prefixCountAt_eq (P : Pattern b.2 a) (d : ℕ) (le : d ≤ 2*n.choose 2+1) :
    prefixCountAt b ha k ((numericWord b ha P).take d) =
      ((wordCut ha P d).retained k).card := by
  rw [prefixCountAt,languageCount,List.length_take,numericWord_length,min_eq_left le,
    Prefix.retained]
  refine card_bij (fun Q _ => Q.val) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_
  · intro Q hQ
    exact mem_filter.mpr ⟨mem_univ _,(numericCut_iff b ha P Q.val d).mpr (mem_filter.mp hQ).2,
      Q.property⟩
  · intro Q hQ
    obtain ⟨ok,cost⟩ := (mem_filter.mp hQ).2
    exact ⟨⟨Q,cost⟩,mem_filter.mpr ⟨mem_univ _,(numericCut_iff b ha P Q d).mp ok⟩,rfl⟩

theorem prefixCountAt_coefficients (P : Pattern b.2 a) (d : ℕ) (le : d ≤ 2*n.choose 2+1) :
    (prefixCountAt b ha k ((numericWord b ha P).take d) : ℤ) =
      ∑ i ∈ range (n*k+1),
        ((wordCut ha P d).countProduct ⟨0,ha⟩ (Polynomial.X : Polynomial ℤ)).coeff i := by
  rw [prefixCountAt_eq b ha k P d le,Prefix.count_retained]

theorem prefixCountAt_zero (u : List ℕ)
    (bad : ¬∃ P : Pattern b.2 a, (numericWord b ha P).take u.length = u) :
    prefixCountAt b ha k u = 0 := by
  refine Nat.eq_zero_of_not_pos fun pos => ?_
  obtain ⟨Q,hQ⟩ := (languageCount_pos (retainedWord b ha k)).mp pos
  exact bad ⟨Q.val,hQ⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine
