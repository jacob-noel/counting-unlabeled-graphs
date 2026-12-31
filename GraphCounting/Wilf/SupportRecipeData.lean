module

public import GraphCounting.Wilf.Support

/-! # A fixed list of equality tests on coloured subsets

Only the required values of the statistics depend on the input.
The finite conjunctions below concatenate lists of these tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open PrimeSearch Turing.MultiTapeTM

/-- Each coordinate has its own unary polynomial-time target. -/
structure Recipe (A : Fin 4 → Type) [∀ j, Fintype (A j)] where
  Index : Type
  [finite : Fintype Index]
  what : Index → Statistic (tier A)
  rhs : Index → ℕ → ℕ
  time : ∀ i, ComputableInPolyTime (rhs i) encUnary encUnary

attribute [instance] Recipe.finite

namespace Recipe

variable {A : Fin 4 → Type} [∀ j, Fintype (A j)]
variable {V : Type} [Fintype V] [DecidableEq V]

def Holds (r : Recipe A) (n : ℕ) (a : Assignment V A) : Prop :=
  ∀ i, quantity a (r.what i) = r.rhs i n

def single (s : Statistic (tier A)) (f : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) : Recipe A where
  Index := Unit
  what _ := s
  rhs _ := f
  time _ := hf

@[simp] theorem holds_single (s : Statistic (tier A)) (f : ℕ → ℕ)
    (hf : ComputableInPolyTime f encUnary encUnary) (n : ℕ) (a : Assignment V A) :
    (single s f hf).Holds n a ↔ quantity a s = f n :=
  ⟨fun h => h (), fun h _ => h⟩

def and (r t : Recipe A) : Recipe A where
  Index := r.Index ⊕ t.Index
  what := Sum.elim r.what t.what
  rhs := Sum.elim r.rhs t.rhs
  time i := by cases i with
    | inl j => exact r.time j
    | inr j => exact t.time j

@[simp] theorem holds_and (r t : Recipe A) (n : ℕ) (a : Assignment V A) :
    (r.and t).Holds n a ↔ r.Holds n a ∧ t.Holds n a := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i | j)
    · exact h i
    · exact k j

variable {ι : Type} [Fintype ι]

def all (r : ι → Recipe A) : Recipe A where
  Index := Σ i, (r i).Index
  what j := (r j.1).what j.2
  rhs j := (r j.1).rhs j.2
  time j := (r j.1).time j.2

@[simp] theorem holds_all (r : ι → Recipe A) (n : ℕ) (a : Assignment V A) :
    (all r).Holds n a ↔ ∀ i, (r i).Holds n a :=
  ⟨fun h i j => h ⟨i,j⟩, fun h j => h j.1 j.2⟩

end Recipe
end GraphCounting.Wilf.Support
