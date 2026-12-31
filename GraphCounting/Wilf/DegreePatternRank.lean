module

public import GraphCounting.Wilf.DegreePatternStream
public import GraphCounting.Wilf.DegreeLanguage
public import GraphCounting.Wilf.DegreePrefixCodec

/-! # Ranked prefixes for a fixed type and choice of sides

The alphabet consists of bit, empty, star and pair codes. Complete
words occur once each. A prefix takes the rank of its first extension,
with a separate convention for the empty prefix at an empty root.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip
open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (k : ℕ)

def retainedWord (P : Table.Retained a k b) := (patternWord ha P.val).map letterCode

def prefixCountAt := languageCount (retainedWord b ha k)

theorem retainedWord_length (P : Table.Retained a k b) :
    (retainedWord b ha k P).length = 2*n.choose 2+1 := by
  rw [retainedWord,List.length_map,patternWord_length]

theorem retainedWord_injective : Function.Injective (retainedWord b ha k) :=
  (List.map_injective_iff.mpr letterCode_injective).comp
    ((patternWord_injective ha).comp Subtype.val_injective)

theorem letterCode_lt (x : Letter a) : letterCode x < 4+a*a := by
  rcases x with (_ | (_ | ⟨i,j⟩)) | (_|_) <;> simp only [letterCode, Bool.false_eq_true, ite_false, ite_true] <;> try omega
  have lt : i.val*a + j.val < (i.val+1)*a := by rw [Nat.succ_mul]; omega
  exact Nat.add_lt_add_left (lt.trans_le (Nat.mul_le_mul_right a i.isLt)) _

theorem retainedWord_digits (P : Table.Retained a k b) :
    ∀ x ∈ retainedWord b ha k P, x < 4+a*a := by
  intro x hx
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hx
  exact letterCode_lt l

theorem prefixCountAt_empty :
    prefixCountAt b ha k [] = Fintype.card (Table.Retained a k b) := by
  simp [prefixCountAt,languageCount]

theorem retained_ranks :
    PrefixRanks (prefixCountAt b ha k) (4+a*a) (2*n.choose 2+1) := by
  intro u pos
  refine ⟨?_,?_,language_prefix_unrank _ (retainedWord_length b ha k)
    (retainedWord_digits b ha k) pos⟩
  · obtain ⟨P,hP⟩ := (languageCount_pos _).mp pos
    have eq := congrArg List.length hP
    rw [List.length_take,retainedWord_length] at eq
    exact eq.symm.trans_le (min_le_right _ _)
  · rw [prefixCountAt_empty]
    exact language_prefix_rank_lt _ pos

def patternRank : Table.Retained a k b ≃ Fin (Fintype.card (Table.Retained a k b)) :=
  Equiv.ofBijective _ (language_rank_bijective _ (retainedWord_length b ha k)
    (retainedWord_digits b ha k) (retainedWord_injective b ha k))

theorem patternRank_unrank (P : Table.Retained a k b) :
    unrank (prefixCountAt b ha k) (4+a*a) (2*n.choose 2+1) (patternRank b ha k P).val =
      retainedWord b ha k P :=
  language_unrank_rank _ (retainedWord_length b ha k) (retainedWord_digits b ha k) P

end GraphCounting.Wilf.Degrees.Reserve.Machine
