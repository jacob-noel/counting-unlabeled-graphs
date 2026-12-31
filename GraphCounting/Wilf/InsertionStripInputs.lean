module

public import GraphCounting.Wilf.InsertionStripValue

/-! # Burnside inputs indexed by retained patterns

Each pattern contributes the table value once for each permutation of
its type. The cost cutoff is inside the sum over side assignments.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Cost LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (M partitions card_fullType)
open scoped Classical

variable {n a k : ℕ} {σ τ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {S : Finset ℕ} {A : Type} [CommSemiring A]

scoped instance patternsFinite (side : Cycles σ → Bool) (a : ℕ) :
    Fintype (Pattern side a) := Fintype.ofFinite _

scoped instance fixedFinite (σ : Equiv.Perm (Fin n)) : Fintype (Fixed σ) :=
  Fintype.ofFinite _

/-- Split the sum over fixed graphs. Both the criterion for retaining
a pattern and the degree tests are free parameters. -/
theorem group_fixed (side : Cycles σ → Bool) (a k : ℕ) (g : Cycles σ → ℕ → A) :
    (∑ P : Pattern side a with patternCost P ≤ n*k, evaluate P g) =
      ∑ G : Fixed σ with total G.val (side ∘ classOf σ) ≤ n*k,
        ∏ c, g c (cycleDegree G.val c) := by
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (realize side a), Fintype.sum_sigma]
  refine sum_congr rfl fun P _ => ?_
  simp_rw [cost_eq, ← value_eq, value, sum_ite_irrel, sum_const_zero]

/-- A degree-restricted fixed graph, with the restrictions ordered as
in the Burnside identity. -/
def passingFixed (S : Finset ℕ) (σ : Equiv.Perm (Fin n)) :=
  Nat.card {x : Degrees.Selected n (· ∈ S) // Fixes σ x.val}

private def reorder (S : Finset ℕ) (σ : Equiv.Perm (Fin n)) :
    {x : Degrees.Selected n (· ∈ S) // Fixes σ x.val} ≃
      {G : Fixed σ // Degrees.Passes (· ∈ S) G.val} where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_patterns (a : ℕ) (σ : Equiv.Perm (Fin n))
    (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) :
    (∑ side : Cycles σ → Bool, ∑ P : Pattern side a with patternCost P ≤ n*k,
      evaluate P (indicator side S)) = passingFixed S σ := by
  rw [passingFixed, Nat.card_congr (reorder S σ), Nat.card_eq_fintype_card,
    Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  simp_rw [group_fixed, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← sum_sides bound G.property]
  exact sum_congr rfl fun side _ => by simp [indicator, prod_boole, ite_and]

private theorem type_eq (σ : Equiv.Perm (Fin n)) :
    Padding.core 1 (fullType σ) = σ.cycleType := by
  rw [fullType_eq]
  exact Padding.core_pad _ fun h => by have := Equiv.Perm.two_le_of_mem_cycleType h; omega

theorem passing_congr (S : Finset ℕ) (eq : fullType σ = fullType τ) :
    passingFixed S σ = passingFixed S τ := by
  have same := (type_eq σ).symm.trans ((congrArg (Padding.core 1) eq).trans (type_eq τ))
  obtain ⟨e,rfl⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr same)
  unfold passingFixed
  refine Nat.card_congr {
    toFun := fun G => ⟨⟨G.val.val.comap e.symm,
      (Degrees.passes_iff _ (SimpleGraph.Iso.comap _ _)).mpr G.val.property⟩, ?_⟩
    invFun := fun H => ⟨⟨H.val.val.comap e,
      (Degrees.passes_iff _ (SimpleGraph.Iso.comap _ _)).mpr H.val.property⟩, ?_⟩
    left_inv := fun G => Subtype.ext (Subtype.ext ?_)
    right_inv := fun H => Subtype.ext (Subtype.ext ?_) }
  · intro i j
    simpa using G.property (e.symm i) (e.symm j)
  · intro i j
    simpa using H.property (e i) (e j)
  · simp [SimpleGraph.comap_comap]
  · simp [SimpleGraph.comap_comap]

/-- The integer input W_P of (11.2). -/
def input (S : Finset ℕ) (P : Pattern side a) :=
  M n (fullType σ) * evaluate P (indicator side S)

theorem input_sum (a : ℕ) (rep : Shape n → Equiv.Perm (Fin n))
    (type_rep : ∀ s, fullType (rep s) = s.val)
    (bound : ∀ s ∈ S, min s (n-1-s) ≤ k) :
    (∑ s : Shape n, ∑ side : Cycles (rep s) → Bool,
      ∑ P : Pattern side a with patternCost P ≤ n*k, input S P) =
      n.factorial * Degrees.count n (· ∈ S) := by
  let shape (σ : Equiv.Perm (Fin n)) : Shape n :=
    ⟨fullType σ,mem_image.mpr ⟨σ,mem_univ _,rfl⟩⟩
  rw [Degrees.burnside, ← sum_fiberwise univ shape]
  refine sum_congr rfl fun s _ => ?_
  have eq : univ.filter (fun σ => shape σ = s) =
      univ.filter (fun σ => fullType σ = s.val) := by
    ext σ
    simp [shape, Subtype.ext_iff]
  simp only [input, ← mul_sum, sum_patterns a (rep s) bound, type_rep, eq]
  change _ = ∑ σ : Equiv.Perm (Fin n) with fullType σ = s.val, passingFixed S σ
  have he (σ) (h : σ ∈ univ.filter (fun σ => fullType σ = s.val)) :
      passingFixed S σ = passingFixed S (rep s) :=
    passing_congr _ ((mem_filter.mp h).2.trans (type_rep s).symm)
  rw [sum_congr rfl he, sum_const, card_fullType s.property, smul_eq_mul]

end GraphCounting.Wilf.Insertion.Strip
