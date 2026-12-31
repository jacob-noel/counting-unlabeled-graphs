module

public import GraphCounting.Wilf.LocalDivisionStage

/-! # Sums over words extending a prefix

The label of a partial choice records the root and the letters chosen so
far. Deleting the last letter identifies the last internal level of a
prefix tree. This level has one vertex per realized prefix, independently
of whether its value vanishes.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision

open Finset

variable {A I J β : Type} [AddCommMonoid A] [Fintype J] [DecidableEq I] [DecidableEq β]

/-- Words may repeat at different roots. At a fixed root they distinguish leaves. -/
structure Words (I J β : Type) (n : ℕ) where
  root : J → I
  word : J → List β
  length : ∀ j, (word j).length = n+1
  unique : Function.Injective (fun j => (root j, word j))

namespace Words

variable {n : ℕ} (T : Words I J β n)

/-- Retain the first k letters. -/
def tag (k : ℕ) (j : J) := (T.root j, (T.word j).take k)

/-- The reduction of a complete value to a residue comes *after* this sum. -/
def value (b : J → A) (i : I) (u : List β) := grouped (T.tag u.length) b (i,u)

/-- Keep all roots, even for an empty set of completions. -/
def valid (i : I) (u : List β) : Prop :=
  u.length ≤ n ∧ (u = [] ∨ (i,u) ∈ Set.range (T.tag u.length))

theorem root_value (b : J → A) (i : I) :
    T.value b i [] = grouped T.root b i := by
  simp [value, grouped, tag]

/-- Full words name at most one leaf. -/
private theorem full_value (r : A → ℤ) (r0 : r 0 = 0) (b : J → A)
    (i : I) (u : List β) (hu : u.length = n+1) :
    r (T.value b i u) = ∑ j with (T.root j, T.word j) = (i,u), r (b j) := by
  have all (j : J) : T.tag u.length j = (T.root j, T.word j) := by
    rw [tag, hu, ← T.length j, List.take_length]
  simp only [value, grouped, all]
  by_cases hi : ∃ j, (T.root j, T.word j) = (i,u)
  · obtain ⟨j,h⟩ := hi
    have one : {k ∈ (univ : Finset J) | (T.root k, T.word k) = (i,u)} = ({j} : Finset J) := by
      ext k
      rw [mem_filter, mem_singleton, ← h]
      exact (and_iff_right (mem_univ _)).trans T.unique.eq_iff
    rw [one, sum_singleton, sum_singleton]
  · push Not at hi
    simp only [sum_filter, hi, ite_false, sum_const_zero, r0]

omit [DecidableEq I] [DecidableEq β] [Fintype J] in
private theorem last_ne_nil (j : J) : T.word j ≠ [] := by
  intro h
  have := T.length j
  simp [h] at this

/-- Group by the last symbol. A nonexistent child contributes zero. -/
theorem last_children [Fintype β] (r : A → ℤ) (r0 : r 0 = 0) (b : J → A)
    (i : I) (u : List β) (hu : u.length = n) :
    ∑ y : β, r (T.value b i (u ++ [y])) =
      grouped (T.tag n) (r ∘ b) (i,u) := by
  have eq (y : β) := T.full_value r r0 b i (u ++ [y]) (by simp [hu])
  simp_rw [eq, grouped, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let last := (T.word j).getLast (T.last_ne_nil j)
  have pair : T.word j = (T.word j).take n ++ [last] := by
    have h := List.dropLast_append_getLast (T.last_ne_nil j)
    rw [List.dropLast_eq_take, T.length] at h
    exact h.symm
  have test (y : β) : (T.root j, T.word j) = (i, u ++ [y]) ↔
      y = last ∧ T.tag n j = (i,u) := by
    rw [Prod.mk.injEq, tag, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hlen : ((T.word j).take n).length = u.length := by simp [T.length, hu]
      obtain ⟨pref,tail⟩ := List.append_inj (pair.symm.trans h₂) hlen
      exact ⟨(List.singleton_inj.mp tail).symm,h₁,pref⟩
    · rintro ⟨rfl,h₁,h₂⟩
      exact ⟨h₁, pair.trans (by rw [h₂])⟩
  simp only [test, ite_and, Fintype.sum_ite_eq', Function.comp_apply]

/-- The realized prefixes at the last proper level. -/
abbrev Parent := Set.range (T.tag n)

def parent : J → T.Parent := Set.rangeFactorization (T.tag n)

omit [Fintype J] [DecidableEq I] [DecidableEq β] in
theorem parent_surjective : Function.Surjective T.parent := Set.rangeFactorization_surjective

theorem parent_value (b : J → A) (p : T.Parent) :
    grouped T.parent b p = T.value b p.val.1 p.val.2 := by
  obtain ⟨j,rfl⟩ := T.parent_surjective p
  have cond (k : J) : T.parent k = T.parent j ↔ T.tag n k = T.tag n j :=
    Subtype.ext_iff
  have len : (T.parent j).val.2.length = n := by
    change ((T.word j).take n).length = n
    simp [T.length]
  rw [value, len]
  simp only [grouped,cond]
  rfl

/-- Shorten all words by one symbol and coalesce duplicates. -/
def init (T : Words I J β (n+1)) : Words I T.Parent β n where
  root p := p.val.1
  word p := p.val.2
  length p := by
    obtain ⟨j,rfl⟩ := T.parent_surjective p
    change ((T.word j).take (n+1)).length = n+1
    simp [T.length]
  unique := fun _ _ e => Subtype.ext e

omit [Fintype J] [DecidableEq I] [DecidableEq β] in
theorem tag_init (T : Words I J β (n+1)) {k : ℕ} (hk : k ≤ n+1) :
    T.init.tag k ∘ T.parent = T.tag k := by
  funext j
  change (T.root j, ((T.word j).take (n+1)).take k) = _
  rw [List.take_take, min_eq_left hk]
  rfl

theorem value_init (T : Words I J β (n+1)) (b : J → A)
    (i : I) (u : List β) (hu : u.length ≤ n+1) :
    T.init.value (grouped T.parent b) i u = T.value b i u := by
  rw [value, grouped_comp, T.tag_init hu]
  rfl

omit [Fintype J] [DecidableEq I] [DecidableEq β] in
theorem valid_init (T : Words I J β (n+1)) (i : I) (u : List β) :
    T.init.valid i u ↔ T.valid i u ∧ u.length ≤ n := by
  unfold valid
  by_cases h : u.length ≤ n
  · have le := Nat.le_succ_of_le h
    have rng : Set.range (T.init.tag u.length) = Set.range (T.tag u.length) := by
      rw [← T.tag_init le, Set.range_comp, Set.range_eq_univ.mpr T.parent_surjective,
        Set.image_univ]
    simp only [h, le, rng, true_and, and_true]
  · simp only [h, false_and, and_false]

end Words

end GraphCounting.Wilf.LocalDivision
