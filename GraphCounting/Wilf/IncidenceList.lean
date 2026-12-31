module

public import GraphCounting.Wilf.Aggregate
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Constructing the list in Theorem 6.1

Vary the entries one at a time. The summation identity proves that
the resulting list contains each vector once, before the tests are
applied. The algorithm for building the list only needs the input.
-/

@[expose] public section

namespace GraphCounting.Wilf.IncidenceList

open Finset Turing.MultiTapeTM ComputableInPolyTime FromTable

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_blocks (l : List ℕ) (f : ℕ → List ℕ) :
    (l.flatMap f).sum = (l.map fun j => (f j).sum).sum := by
  induction l <;> simp_all

private theorem list_box (T : Finset ι) :
    ∃ L : ℕ × (ι → ℕ) → List (ι → ℕ),
      ComputableInPolyTime L (encProd encUnary (encPi encUnary)) (encList (encPi encUnary)) ∧
      ∀ n a (g : (ι → ℕ) → ℕ), ((L (n,a)).map g).sum = ∑ b ∈ box T n a, g b := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun x => [x.2], cons' (snd _ _) (const []), ?_⟩
    intro n a g
    simp [box, Fintype.piFinset_singleton]
  | @insert i T hi ih =>
    obtain ⟨L,poly,rep⟩ := ih
    refine ⟨fun x => (List.range x.1).flatMap (fun j => L (x.1,Function.update x.2 i j)), ?_, ?_⟩
    · have first := fst encUnary (encPi (Index := ι) encUnary)
      have orig := fst (encProd encUnary (encPi (Index := ι) encUnary)) encUnary
      have old := (snd encUnary (encPi (Index := ι) encUnary)).comp orig
      have val := snd (encProd encUnary (encPi (Index := ι) encUnary)) encUnary
      exact flatMapWithInput (ComputableInPolyTime.range.comp first)
        (poly.comp ((first.comp orig).prod (pi_update old val i)))
    · intro n a g
      simp only [List.map_flatMap, sum_blocks, rep, box_insert T hi,
        ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

private theorem indicators {X : Type} [DecidableEq X] {l : List X} {s : Finset X}
    (h : ∀ g : X → ℕ, (l.map g).sum = ∑ b ∈ s, g b) : l.Nodup ∧ l.toFinset = s := by
  have hits (a : X) : l.count a = if a ∈ s then 1 else 0 := by
    have eq (v : List X) : v.count a = (v.map fun x => if x = a then 1 else 0).sum := by
      induction v with
      | nil => simp
      | cons x v ih => simp [List.count_cons, ih, Nat.add_comm]
    rw [eq, h, sum_ite_eq']
  constructor
  · exact List.nodup_iff_count_le_one.mpr fun a => by rw [hits]; split <;> omega
  · ext a
    rw [List.mem_toFinset, ← List.count_pos_iff, hits]
    by_cases ha : a ∈ s <;> simp [ha]

/-- Enumerate the accepted vectors in a box of any polynomial-time unary size. -/
theorem enumerateBox {size : ℕ → ℕ} {test : ℕ → (ι → ℕ) → Bool}
    (hs : ComputableInPolyTime size encUnary encUnary)
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd encUnary (encPi encUnary)) encBool) :
    ∃ E : ℕ → List (ι → ℕ), ComputableInPolyTime E encUnary (encList (encPi encUnary)) ∧
      ∀ n, (E n).Nodup ∧ (E n).toFinset =
        (Fintype.piFinset (fun _ : ι => range (size n))).filter (fun v => test n v = true) := by
  obtain ⟨L,poly,rep⟩ := list_box (univ : Finset ι)
  let list (n : ℕ) := L (size n, fun _ => 0)
  have time : ComputableInPolyTime list encUnary (encList (encPi encUnary)) :=
    poly.comp (hs.prod (const _))
  refine ⟨fun n => (list n).filter (test n), filterWithInput time ht, fun n => ?_⟩
  obtain ⟨unique,eq⟩ := indicators (rep (size n) (fun _ => 0))
  refine ⟨unique.filter _, ?_⟩
  simp only [list, List.toFinset_filter, eq, box, mem_univ, ite_true]

/-- The polynomial-time list E of the accepted data vectors. -/
theorem enumerate {size : ℕ → ℕ} {test : ℕ → (ι → ℕ) → Bool}
    (hs : ComputableInPolyTime size encUnary encUnary)
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd encUnary (encPi encUnary)) encBool) :
    ∃ E : ℕ → List (ι → ℕ), ComputableInPolyTime E encUnary (encList (encPi encUnary)) ∧
      ∀ n, (E n).Nodup ∧ (E n).toFinset =
        (Fintype.piFinset (fun _ : ι => range (size n ^ 6 + 1))).filter (fun v => test n v = true) :=
  enumerateBox (size := fun n => size n ^ 6 + 1)
    (unary_add' ((unary_pow 6).comp hs) (const 1)) ht

end GraphCounting.Wilf.IncidenceList
