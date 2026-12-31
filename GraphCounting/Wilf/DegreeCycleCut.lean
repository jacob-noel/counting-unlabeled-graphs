module

public import GraphCounting.Wilf.DegreeDoubleGridCycles
public import GraphCounting.Wilf.DegreeGridEdge

/-! # The cycle join of Table 11.1

A prefix assigns a pair consisting of a side and a grid point at every
visited label. The pair must be constant on each cycle. The remaining
cycles are summed independently before extracting the cost window.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (M)
open scoped Classical

variable {n h : ℕ} (pos : 0 < n) (s : Shape n) (y : Tuple n (ZMod h))

theorem cycleTree_valid_iff (u : List (Bool × ZMod h)) :
    (cycleTree pos h).valid (s,y) u ↔ u.length ≤ n-1 ∧
      ∃ f : Cycles (rep s) → Bool × ZMod h, (cycleWord (rep s) f).take u.length = u := by
  rw [Words.valid]
  apply and_congr_right'
  constructor
  · rintro (rfl | ⟨⟨⟨⟨t,b⟩,x⟩,v⟩,eq⟩)
    · exact ⟨fun _ => (false,0),rfl⟩
    · have root : (t,v) = (s,y) := (Prod.mk.inj eq).1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj root
      exact ⟨fun c => (b c,x c),(Prod.mk.inj eq).2⟩
  · rintro ⟨f,eq⟩
    exact Or.inr ⟨⟨⟨⟨s,fun c => (f c).1⟩,fun c => (f c).2⟩,y⟩,Prod.ext rfl eq⟩

variable [Fact h.Prime] (k : ℕ) (S : Finset ℕ) (hn : n < h)

theorem cycleTree_zero (u : List (Bool × ZMod h))
    (bad : ¬∃ f : Cycles (rep s) → Bool × ZMod h, (cycleWord (rep s) f).take u.length = u) :
    (cycleTree pos h).value (row k S hn) (s,y) u = 0 := by
  rw [Words.value,grouped]
  refine sum_eq_zero ?_
  rintro ⟨⟨⟨t,b⟩,x⟩,v⟩ mem
  have eq := (mem_filter.mp mem).2
  have root : (t,v) = (s,y) := (Prod.mk.inj eq).1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj root
  exact (bad ⟨fun c => (b c,x c),(Prod.mk.inj eq).2⟩).elim

theorem cycleWord_pair_take_iff {B X : Type} (σ : Equiv.Perm (Fin n))
    (b side : Cycles σ → B) (j x : Cycles σ → X) (d : ℕ) :
    (cycleWord σ (fun c => (b c,j c))).take ((cycleWord σ (fun c => (side c,x c))).take d).length =
        (cycleWord σ (fun c => (side c,x c))).take d ↔
      (∀ c ∈ chosen σ d, b c = side c) ∧ (∀ c ∈ chosen σ d, j c = x c) := by
  have len : (cycleWord σ (fun c => (side c,x c))).length =
      (cycleWord σ (fun c => (b c,j c))).length := by simp [cycleWord]
  rw [List.length_take,len,← List.take_take,List.take_length,cycleWord_take_iff]
  simp only [Prod.mk.injEq, forall_and]

/-- Every completing choice of sides and points occurs exactly once. -/
private theorem cycleTree_sum (side : Cycles (rep s) → Bool)
    (x : Cycles (rep s) → ZMod h) (d : ℕ) :
    (cycleTree pos h).value (row k S hn) (s,y)
      ((cycleWord (rep s) (fun c => (side c,x c))).take d) =
      (M n s.val : Base n h) *
        ∑ b : Cycles (rep s) → Bool with ∀ c ∈ chosen (rep s) d, b c = side c,
          ∑ j : Cycles (rep s) → ZMod h with ∀ c ∈ chosen (rep s) d, j c = x c,
            edge hn S k b j y := by
  rw [Words.value,grouped,mul_sum]
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => ⟨⟨⟨s,p.1⟩,p.2⟩,y⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b,j⟩ hm
    simp only [mem_product,mem_filter,mem_univ,true_and] at hm ⊢
    exact Prod.ext rfl ((cycleWord_pair_take_iff _ b side j x d).mpr hm)
  · rintro ⟨b,j⟩ _ ⟨b',j'⟩ _ e
    simpa using e
  · rintro ⟨⟨⟨t,b⟩,j⟩,v⟩ hm
    have eq := (mem_filter.mp hm).2
    have root : (t,v) = (s,y) := (Prod.mk.inj eq).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj root
    refine ⟨(b,j),?_,rfl⟩
    simp only [mem_product,mem_filter,mem_univ,true_and]
    exact (cycleWord_pair_take_iff _ b side j x d).mp (Prod.mk.inj eq).2

theorem cycleTree_cut (wide : degreeCap n < h) (hs : ∀ i ∈ S, i < n)
    (side : Cycles (rep s) → Bool) (x : Cycles (rep s) → ZMod h) (d : ℕ) :
    (cycleTree pos h).value (row k S hn) (s,y)
      ((cycleWord (rep s) (fun c => (side c,x c))).take d) =
      (M n s.val : Base n h) * Truncated.coefficients _ _
        (Cost.doubleMean (Fourier.points hn) (Cost.partialBase (chosen (rep s) d) side) (n*k)
          (Cost.cycleValue (Fourier.points hn) y (Truncated.z _ _) S (chosen (rep s) d) side x)) := by
  rw [cycleTree_sum, Cost.doubleMean_cycles _ _ Truncated.z_nil wide hn
    (Nat.factorial_pos n) (factorial_zero n h) hs]
  simp only [edge,map_sum]

end GraphCounting.Wilf.Insertion.Strip.Table
