module

public import GraphCounting.Wilf.LocalDivisionPrefix

/-! # A local addition network for sums indexed by words

Every internal node has a unique root and proper prefix. The local
excess depends only on the prefix value and the values at its one-letter
extensions. Reversing this construction gives the join over the same keys.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Words

open Finset

variable {A I J β : Type} [AddCommMonoid A] [Fintype I] [Fintype J] [Fintype β]
  [DecidableEq I] [DecidableEq β] {n : ℕ}

/-- Read the parent and subtract every child, including zero values for
missing extensions. -/
def difference (T : Words I J β n) (b : J → A) (r : A → ℤ) (p : I × List β) : ℤ :=
  r (T.value b p.1 p.2) - ∑ y : β, r (T.value b p.1 (p.2 ++ [y]))

omit [Fintype I] in
/-- At most one summand per letter is needed when the verifier computes
the carry index. -/
theorem difference_bound (T : Words I J β n) (b : J → A)
    {r : A → ℤ} {L : ℕ} (bound : ∀ a, 0 ≤ r a ∧ r a ≤ L) (p : I × List β) :
    -(↑(Fintype.card β) * (L : ℤ)) ≤ T.difference b r p ∧ T.difference b r p ≤ L := by
  have lo : 0 ≤ ∑ y : β, r (T.value b p.1 (p.2 ++ [y])) :=
    sum_nonneg fun _ _ => (bound _).1
  have hi : ∑ y : β, r (T.value b p.1 (p.2 ++ [y])) ≤ (Fintype.card β : ℤ) * L := by
    calc
      _ ≤ ∑ _ : β, (L : ℤ) := sum_le_sum fun _ _ => (bound _).2
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have := bound (T.value b p.1 p.2)
  unfold difference
  omega

/-- The node descriptions and their values are part of the construction. -/
structure Tree (T : Words I J β n) (a : I → A) (b : J → A) where
  stage : Stage a b
  label : stage.Node → I × List β
  unique : Function.Injective label
  complete : ∀ i u, (i,u) ∈ Set.range label ↔ T.valid i u
  excess : ∀ (r : A → ℤ), r 0 = 0 → ∀ v, stage.excess r v = T.difference b r (label v)

namespace Tree

variable {T : Words I J β n} {a : I → A} {b : J → A}

theorem valid (P : T.Tree a b) (v : P.stage.Node) :
    T.valid (P.label v).1 (P.label v).2 :=
  (P.complete _ _).mp ⟨v,rfl⟩

/-- Splitting a one-letter word uses one node for each root. -/
def first (T : Words I J β 0) (h : a = grouped T.root b) : T.Tree a b where
  stage := Stage.split T.root h
  label i := (i,[])
  unique := fun _ _ e => (Prod.mk.inj e).1
  complete i u := by
    constructor
    · rintro ⟨j,e⟩
      have eq : [] = u := (Prod.mk.inj e).2
      subst u
      exact ⟨by simp,Or.inl rfl⟩
    · rintro ⟨hu,_⟩
      have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
      exact ⟨i,by rw [eq]⟩
  excess r hr i := by
    change I at i
    rw [Stage.excess_split, difference, T.last_children r hr b i [] rfl, T.root_value, h]
    congr 1
    simp [grouped, tag]

omit [Fintype I] [Fintype J] [Fintype β] [DecidableEq I] [DecidableEq β] in
private theorem last_length (T : Words I J β n) (p : T.Parent) :
    p.val.2.length = n := by
  obtain ⟨j,rfl⟩ := T.parent_surjective p
  change ((T.word j).take n).length = n
  simp [T.length]

/-- Add the last layer of nodes, joining each leaf to its parent. -/
def extend (T : Words I J β (n+1)) (P : T.init.Tree a (grouped T.parent b)) :
    T.Tree a b where
  stage := P.stage.connect (Stage.split T.parent rfl)
  label := Sum.elim P.label Subtype.val
  unique := by
    have ne (v : P.stage.Node) (p : T.Parent) : P.label v ≠ p.val := by
      intro e
      have h := (P.valid v).1
      rw [e, last_length] at h
      omega
    intro v w
    cases v with
    | inl u =>
      cases w with
      | inl z => exact fun e => congrArg Sum.inl (P.unique e)
      | inr z => exact fun e => (ne u z e).elim
    | inr u =>
      cases w with
      | inl z => exact fun e => (ne z u e.symm).elim
      | inr z => exact fun e => congrArg Sum.inr (Subtype.ext e)
  complete i u := by
    constructor
    · rintro ⟨v,hv⟩
      change P.stage.Node ⊕ T.Parent at v
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (_, _) = (i,u) from hv)
      cases v with
      | inl v => exact ((T.valid_init _ _).mp (P.valid v)).1
      | inr p =>
        have len := last_length T p
        exact ⟨len.le, Or.inr (by change p.val ∈ Set.range (T.tag p.val.2.length)
                                  rw [len]; exact p.property)⟩
    · intro valid
      by_cases h : u.length ≤ n
      · obtain ⟨v,e⟩ := (P.complete i u).mpr ((T.valid_init i u).mpr ⟨valid,h⟩)
        exact ⟨.inl v,e⟩
      · have len := valid.1
        have len' : u.length = n+1 := by omega
        have mem : (i,u) ∈ Set.range (T.tag (n+1)) := by
          have mem := valid.2.resolve_left (by intro e; simp [e] at len')
          rwa [len'] at mem
        exact ⟨.inr ⟨(i,u),mem⟩,rfl⟩
  excess r hr v := by
    cases v with
    | inl v =>
      rw [Stage.excess_left, P.excess r hr]
      have h := (P.valid v).1
      change _ = T.difference b r (P.label v)
      unfold difference
      rw [T.value_init b _ _ (Nat.le_succ_of_le h)]
      congr 1
      apply sum_congr rfl
      intro y _
      rw [T.value_init b _ _ (by simp [h])]
    | inr p =>
      change T.Parent at p
      change _ = T.difference b r p.val
      erw [Stage.excess_right, Stage.excess_split, T.parent_value]
      unfold difference
      rw [T.last_children r hr b _ _ (last_length T p)]
      have e (j : J) : T.parent j = p ↔ T.tag (n+1) j = p.val := Subtype.ext_iff
      simp only [grouped, e]

end Tree

/-- The prefix convention after Lemma 8.2. Each internal word extends to
a leaf, except that an empty root is always retained. -/
def tree (T : Words I J β n) {a : I → A} {b : J → A}
    (h : a = grouped T.root b) : T.Tree a b := by
  induction n generalizing J with
  | zero => exact Tree.first T h
  | succ n ih =>
    apply Tree.extend T
    apply ih T.init
    rw [grouped_comp]
    exact h

end GraphCounting.Wilf.LocalDivision.Words
