module

public import GraphCounting.Wilf.IncidenceTotals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The complete incidence vector of Section 5

One coordinate per letter, one per ordered pair of letters on
successive layers, and one per subset of the second alphabet.
A predicate on a union of letters reads a sum of coordinates.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Support.IncidenceVector

open Finset PrimeSearch Turing.MultiTapeTM ComputableInPolyTime

variable {A : Fin 4 → Type} [∀ j, Fintype (A j)]

abbrev Index (A : Fin 4 → Type) :=
  (Σ j : {j : Fin 4 // 0 < j}, A j.val) ⊕ (A 1 × A 2) ⊕ (A 2 × A 3) ⊕ Finset (A 2)

def what : Index A → Statistic (tier A)
  | .inl ⟨j,a⟩ => population j.val j.property {a}
  | .inr (.inl (a,b)) => containment 1 2 (by decide) (by decide) {a} {b}
  | .inr (.inr (.inl (a,b))) => containment 2 3 (by decide) (by decide) {a} {b}
  | .inr (.inr (.inr I)) => overlap I

def Reads (s : Statistic (tier A)) : Prop :=
  ∃ g : (Index A → ℕ) → ℕ, ComputableInPolyTime g (encPi encUnary) encUnary ∧
    ∀ d (a : Assignment (Fin d) A), g (fun i => quantity a (what i)) = quantity a s

theorem reads_what (i : Index A) : Reads (what i) :=
  ⟨fun v => v i, pi_apply _ i, fun _ _ => rfl⟩

@[simp] theorem reads_population (j : Fin 4) (hj : 0 < j) (I : Finset (A j)) :
    Reads (population (A := A) j hj I) := by
  classical
  let coord (x : A j) : Index A := .inl ⟨⟨j,hj⟩,x⟩
  refine ⟨fun v => ∑ x ∈ I, v (coord x), Markers.sum_poly I (fun x => pi_apply _ (coord x)), ?_⟩
  intro d a
  change ∑ x ∈ I, (cells a j {x}).card = (cells a j I).card
  have eq (J : Finset (A j)) : cells a j J = univ.filter fun s => a j s ∈ J := by
    ext
    simp
  simp_rw [eq, mem_singleton]
  exact sum_card_fiberwise_eq_card_filter univ I (a j)

@[simp] theorem reads_overlap (I : Finset (A 2)) : Reads (overlap (A := A) I) :=
  reads_what (.inr (.inr (.inr I)))

@[simp] theorem reads_12 (x : A 1) (y : A 2) :
    Reads (containment (A := A) 1 2 (by decide) (by decide) {x} {y}) :=
  reads_what (.inr (.inl (x,y)))

@[simp] theorem reads_23 (x : A 2) (y : A 3) :
    Reads (containment (A := A) 2 3 (by decide) (by decide) {x} {y}) :=
  reads_what (.inr (.inr (.inl (x,y))))

def Uses (r : Recipe A) := ∀ i, Reads (r.what i)

@[simp] theorem uses_and (r s : Recipe A) : Uses (r.and s) ↔ Uses r ∧ Uses s :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, by
    rintro ⟨h,k⟩ (i|j)
    · exact h i
    · exact k j⟩

@[simp] theorem uses_all {ι : Type} [Fintype ι] (r : ι → Recipe A) :
    Uses (Recipe.all r) ↔ ∀ i, Uses (r i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h j => h j.1 j.2⟩

@[simp] theorem uses_single (s : Statistic (tier A)) (f : ℕ → ℕ) (hf) :
    Uses (Recipe.single s f hf) ↔ Reads s :=
  ⟨fun h => h (), fun h _ => h⟩

/-- Use every coordinate of the table, including those that do not enter
the test for this particular verifier. -/
theorem presentation [Unique (A 0)] {ι : Type} [Fintype ι] {size f target : ℕ → ℕ}
    (r : Recipe A) (extra : ι → Statistic (tier A)) (base : Uses r)
    (more : ∀ i, Reads (extra i)) (ht : ComputableInPolyTime target encUnary encUnary)
    (hp : ∀ n, 0 < size n)
    (count : ∀ n, Nat.card {a : Assignment (Fin (size n)) A //
      r.Holds n a ∧ (∑ i, quantity a (extra i)) = target n} = (size n).factorial * f n) :
    Nonempty (Presentation size f) := by
  have h : ∀ i, Reads (Sum.elim r.what extra i) := by
    rintro (i|i)
    · exact base i
    · exact more i
  choose g poly eq using h
  let read (v : Index A → ℕ) (i : r.Index ⊕ ι) := g i v
  have time : ComputableInPolyTime read (encPi encUnary) (encPi encUnary) :=
    ComputableInPolyTime.pi poly
  let test (n : ℕ) (v : Index A → ℕ) := r.checkTotal target n (read v)
  let := colourOrder A
  refine ⟨⟨Colour A, tier A, Index A, what, test, ?_, ?_⟩⟩
  · exact (r.checkTotal_poly (ι := ι) ht).comp ((fst _ _).prod (time.comp (snd _ _)))
  · intro n
    rw [familyLabels_card _ _ (hp n) (Fintype.card_fin _), ← count n]
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro a
    have same : read (fun i => quantity a (what i)) =
        fun i => quantity a (Sum.elim r.what extra i) := funext fun i => eq i _ a
    simp [test, same, Recipe.checkTotal]

end GraphCounting.Wilf.Support.IncidenceVector
