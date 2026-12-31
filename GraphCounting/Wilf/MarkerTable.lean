module

public import GraphCounting.Wilf.MarkerClasses
public import GraphCounting.Wilf.MarkerBounds

/-! # The upper triangle of the class table in §4

An entry records the sum of the pairwise gcds within one class or
between two classes. Each unordered pair contributes exactly once.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset

variable (ι : Type) [Fintype ι] [LinearOrder ι]

def triangle : Finset (ι × ι) :=
  (univ ×ˢ univ).filter fun a => a.1 ≤ a.2

variable {ι}

@[simp] theorem mem_triangle {a : ι × ι} : a ∈ triangle ι ↔ a.1 ≤ a.2 := by
  simp [triangle]

def entry (f : ι → Multiset ℕ) (a : ι × ι) : ℕ :=
  if a.1 = a.2 then G (f a.1) else cross (f a.1) (f a.2)

def weight (q : ι → ℕ) (a : ι × ι) := (q a.1).gcd (q a.2)

def code (q : ι → ℕ) (A : ι × ι → ℕ) : ℕ := ∑ a ∈ triangle ι, weight q a * A a

theorem exponent_eq (q : ι → ℕ) (f : ι → Multiset ℕ) :
    exponent q f = code q (entry f) := by
  rw [exponent, ← sum_add_distrib, code, triangle, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  have eq : univ.filter (fun j => i ≤ j) = insert i (univ.filter fun j => i < j) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  simp only [← sum_filter]
  rw [eq, sum_insert (by simp)]
  simp only [weight, Nat.gcd_self, entry, ite_true]
  apply congrArg (q i * G (f i) + ·)
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (ne_of_lt (mem_filter.mp hj).2)]

theorem entry_bound {S K : ι → ℕ} {B : ℕ} (hS : ∀ i, S i ≤ B)
    {f : ι → Multiset ℕ} (hf : f ∈ tuples S K) (a : ι × ι) : entry f a ≤ B^2 := by
  have h := mem_tuples.mp hf
  have size (i : ι) := (h i).1.le.trans (hS i)
  unfold entry
  split
  · exact G_bound (size _) (h _).2.2
  · exact cross_bound (size _) (size _) (h _).2.2 (h _).2.2

/-- The unscaled table, with integer mass equal to the number of tuples
of permutations. -/
noncomputable def cell (S K : ι → ℕ) (A : ι × ι → ℕ) : ℕ :=
  ∑ f ∈ tuples S K with ∀ i ∈ triangle ι, entry f i = A i,
    ∏ i, classSize (S i) (f i)

end GraphCounting.Wilf.Markers
