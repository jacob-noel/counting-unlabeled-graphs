module

public import GraphCounting.Wilf.SupportRecipeData
public import GraphCounting.Wilf.SupportSelectors
public import GraphCounting.Wilf.RunReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Fixed conjunctions give presentations

A local compatibility table is enforced by one zero-containment test
for each forbidden colour pair. A finite recipe then compiles to a
polynomial-time test of numerical observations. Its counting proof
only needs to concern assignments to subsets of the vertex set.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support.Recipe

open Finset PrimeSearch Turing.MultiTapeTM ComputableInPolyTime

variable {A : Fin 4 → Type} [∀ j, Fintype (A j)]

/-- Incompatible pairs of labels are fixed independently of the input. -/
noncomputable def allow (j k : Fin 4) (hj : 0 < j) (hjk : j < k)
    (ok : A j → A k → Prop) : Recipe A := by
  classical
  exact all fun b : {z : A j × A k // ¬ok z.1 z.2} =>
    single (containment (A := A) j k hj hjk {b.val.1} {b.val.2}) (fun _ => 0) (const 0)

@[simp] theorem holds_allow {V : Type} [Fintype V] [DecidableEq V]
    (j k : Fin 4) (hj : 0 < j) (hjk : j < k)
    (ok : A j → A k → Prop) (n : ℕ) (a : Assignment V A) :
    (allow j k hj hjk ok).Holds n a ↔
      ∀ (s : Cell V j) (t : Cell V k), s.val ⊆ t.val → ok (a j s) (a k t) := by
  classical
  simp only [allow, holds_all, holds_single, containment_zero_iff, mem_singleton]
  constructor
  · intro h s t sub
    by_contra fail
    exact h ⟨(a j s, a k t),fail⟩ s t rfl rfl sub
  · intro h b s t hs ht sub
    exact b.property (hs ▸ ht ▸ h s t sub)

variable (r : Recipe A)

def checkOn (I : Finset r.Index) (x : ℕ × (r.Index → ℕ)) : Bool :=
  decide (∀ i ∈ I, x.2 i = r.rhs i x.1)

/-- The decoder takes one unary observation at each fixed coordinate. -/
def check (n : ℕ) (values : r.Index → ℕ) : Bool :=
  r.checkOn univ (n, values)

@[simp] theorem check_iff {V : Type} [Fintype V] [DecidableEq V]
    (n : ℕ) (a : Assignment V A) :
    r.check n (fun i => quantity a (r.what i)) = true ↔ r.Holds n a := by
  simp [check, checkOn, Holds]

private theorem check_on (I : Finset r.Index) :
    ComputableInPolyTime (r.checkOn I) (encProd encUnary (encPi encUnary)) encBool := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have eq : r.checkOn ∅ = (fun _ => true) := by funext x; simp [checkOn]
    rw [eq]
    exact const true
  | insert i I _ ih =>
    have eq : r.checkOn (insert i I) =
        fun x => (x.2 i == r.rhs i x.1) && r.checkOn I x := by
      funext x
      rw [Bool.eq_iff_iff]
      simp [checkOn]
    rw [eq]
    exact bool_and' (unary_beq ((pi_apply encUnary i).comp (snd encUnary _))
      ((r.time i).comp (fst encUnary _))) ih

theorem check_poly :
    ComputableInPolyTime (Function.uncurry r.check)
      (encProd encUnary (encPi encUnary)) encBool :=
  r.check_on univ

theorem count [Unique (A 0)] (n d : ℕ) (hd : 0 < d) :
    (familyLabels d r.what (r.check n)).card =
      Nat.card {a : Assignment (Fin d) A // r.Holds n a} := by
  rw [familyLabels_card _ _ hd (Fintype.card_fin d)]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun a => r.check_iff n a))

/-- Realize a count of abstract assignments as a numerical presentation
using the same tests. -/
theorem presentation [Unique (A 0)] {size f : ℕ → ℕ} (hp : ∀ n, 0 < size n)
    (count : ∀ n, Nat.card {a : Assignment (Fin (size n)) A // r.Holds n a} =
      (size n).factorial * f n) : Nonempty (Presentation size f) := by
  let := colourOrder A
  exact ⟨⟨Colour A, tier A, r.Index, r.what, r.check, r.check_poly,
    fun n => (r.count n _ (hp n)).trans (count n)⟩⟩

end GraphCounting.Wilf.Support.Recipe
