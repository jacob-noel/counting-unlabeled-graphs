module

public import GraphCounting.Wilf.DegreeNetwork

/-! # The grid split in Table 11.1

A cycle enters the grid at its first label. Further labels of the same
cycle must repeat its point. Such a step has just one possible child,
even when the parent evaluates to zero.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision
open GraphCounting.Wilf.Membership (M)
open scoped Classical

variable {n a k h : ℕ}

def chosen (σ : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Cycles σ) :=
  univ.filter fun c => ∃ i : Fin n, i.val < d ∧ classOf σ i = c

theorem mem_chosen (σ : Equiv.Perm (Fin n)) (d : ℕ) (c : Cycles σ) :
    c ∈ chosen σ d ↔ ∃ i : Fin n, i.val < d ∧ classOf σ i = c := by
  simp [chosen]

/-- Agreement of the expanded words is exactly agreement on the cycles
already visited. This description also applies to the later cycle join. -/
theorem cycleWord_take_iff {X : Type} (σ : Equiv.Perm (Fin n))
    (y x : Cycles σ → X) (d : ℕ) :
    (cycleWord σ y).take d = (cycleWord σ x).take d ↔
      ∀ c ∈ chosen σ d, y c = x c := by
  constructor
  · intro eq c mem
    obtain ⟨i,lt,rfl⟩ := (mem_chosen σ d c).mp mem
    have hi : i.val < ((cycleWord σ y).take d).length := by
      simp only [cycleWord,List.length_take,List.length_ofFn]
      exact lt_min lt i.isLt
    simpa only [cycleWord,List.getElem_take,List.getElem_ofFn,Function.comp_apply] using
      List.getElem_of_eq eq hi
  · intro agree
    refine List.ext_getElem (by simp [cycleWord]) fun i hi _ => ?_
    rw [cycleWord,List.length_take,List.length_ofFn,lt_min_iff] at hi
    let j : Fin n := ⟨i,hi.2⟩
    have mem := (mem_chosen σ d (classOf σ j)).mpr ⟨j,hi.1,rfl⟩
    simpa only [cycleWord,List.getElem_take,List.getElem_ofFn,Function.comp_apply] using
      agree _ mem

variable (pos : 0 < n) (b : Sides n) (P : Retained a k b)

theorem gridTree_valid_iff (u : List (ZMod h)) :
    (gridTree pos a k h).valid ⟨b,P⟩ u ↔
      u.length ≤ n-1 ∧ ∃ x : GridAt h b, (cycleWord (rep b.1) x).take u.length = u := by
  rw [Words.valid]
  apply and_congr_right'
  constructor
  · rintro (rfl | ⟨⟨c,Q,y⟩,eq⟩)
    · exact ⟨fun _ => 0,rfl⟩
    · have root : (⟨c,Q⟩ : Start n a k) = ⟨b,P⟩ := (Prod.mk.inj eq).1
      cases root
      exact ⟨y,(Prod.mk.inj eq).2⟩
  · rintro ⟨x,eq⟩
    exact Or.inr ⟨⟨b,P,x⟩,Prod.ext rfl eq⟩

variable [Fact h.Prime] (S : Finset ℕ) (hn : n < h)

/-- Each completing tuple occurs once at a fixed pattern. -/
private theorem gridTree_sum (u : List (ZMod h)) :
    (gridTree pos a k h).value (split a k S hn) ⟨b,P⟩ u =
      (M n b.1.val : Base n h) * ∑ y : GridAt h b with
        (cycleWord (rep b.1) y).take u.length = u,
        evaluate P.val (gateAt (factorialGrid hn) S b.2 y) := by
  rw [Words.value,grouped,mul_sum]
  symm
  refine sum_bij (fun y _ => ⟨b,P,y⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy ⊢
    exact Prod.ext rfl hy
  · intro y _ z _ e
    simpa using e
  · rintro ⟨c,Q,y⟩ hy
    simp only [mem_filter,mem_univ,true_and] at hy
    have root : (⟨c,Q⟩ : Start n a k) = ⟨b,P⟩ := (Prod.mk.inj hy).1
    cases root
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,(Prod.mk.inj hy).2⟩,rfl⟩

theorem gridTree_zero (u : List (ZMod h))
    (bad : ¬∃ x : GridAt h b, (cycleWord (rep b.1) x).take u.length = u) :
    (gridTree pos a k h).value (split a k S hn) ⟨b,P⟩ u = 0 := by
  rw [gridTree_sum]
  push Not at bad
  simp [bad]

theorem gridTree_cut (hs : ∀ s ∈ S, s < n) (x : GridAt h b) (d : ℕ) :
    (gridTree pos a k h).value (split a k S hn) ⟨b,P⟩ ((cycleWord (rep b.1) x).take d) =
      (M n b.1.val : Base n h) *
        evaluate P.val (prefixGate (factorialGrid hn) S b.2 x (chosen (rep b.1) d)) := by
  rw [gridTree_sum,split_prefix (factorialGrid hn) hn hs]
  apply congrArg (_ * ·)
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  have len : (cycleWord (rep b.1) x).length = (cycleWord (rep b.1) y).length := by
    simp [cycleWord]
  simp only [mem_filter,mem_univ,true_and]
  rw [List.length_take,len,← List.take_take,List.take_length,cycleWord_take_iff]

end GraphCounting.Wilf.Insertion.Strip.Table
