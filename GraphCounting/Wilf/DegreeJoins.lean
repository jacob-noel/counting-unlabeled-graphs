module

public import GraphCounting.Wilf.DegreeEdges
public import GraphCounting.Wilf.DegreeCyclePerm
public import GraphCounting.Wilf.DegreeTypeLengths

/-! # The five summations of Table 11.1

Each equality identifies the boundary of two consecutive prefix trees.
The type determines the cycles, and the sides determine which pattern
indices exist. Retaining both dependencies avoids extending the table by
invalid patterns.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (M partitions)
open scoped Classical

variable {n h : ℕ} [Fact h.Prime]

/-- The standard permutation of §9, with increasing consecutive cycles
in order of length. -/
@[irreducible] def rep (s : Shape n) :=
  Consecutive.perm (Consecutive.lengths s) (Consecutive.lengths_size s)

theorem rep_eq (s : Shape n) :
    rep s = Consecutive.perm (Consecutive.lengths s) (Consecutive.lengths_size s) := by
  unfold rep
  rfl

theorem type_rep (s : Shape n) : fullType (rep s) = s.val := by
  rw [rep_eq,Consecutive.type_perm _ _ (Consecutive.lengths_pos s),Consecutive.lengths_type]

abbrev Sides (n : ℕ) := Σ s : Shape n, Cycles (rep s) → Bool
abbrev Retained (a k : ℕ) (b : Sides n) :=
  {p : Pattern b.2 a // patternCost p ≤ n*k}
abbrev GridAt (h : ℕ) (b : Sides n) := Cycles (rep b.1) → ZMod h
abbrev Start (n a k : ℕ) := Σ b : Sides n, Retained a k b
abbrev Both (n a k h : ℕ) := Σ b : Sides n, Retained a k b × GridAt h b
abbrev EmptyAt (n h : ℕ) := Σ b : Sides n, GridAt h b
abbrev Rows (n h : ℕ) := EmptyAt n h × Tuple n (ZMod h)
abbrev Columns (n h : ℕ) := Shape n × Tuple n (ZMod h)

def left {a k h : ℕ} (j : Both n a k h) : Start n a k := ⟨j.1,j.2.1⟩
def right {a k h : ℕ} (j : Both n a k h) : EmptyAt n h := ⟨j.1,j.2.2⟩
def forget (j : Rows n h) : Columns n h := (j.1.1.1,j.2)

variable (a k : ℕ) (S : Finset ℕ) (hn : n < h)

def weight (j : Start n a k) := input S j.2.val

def split (j : Both n a k h) : Base n h :=
  (M n j.1.1.val : Base n h) * evaluate j.2.1.val
    (gateAt (factorialGrid hn) S j.1.2 j.2.2)

def joined (j : EmptyAt n h) : Base n h :=
  (M n j.1.1.val : Base n h) * emptyValue hn k j.1.2 S j.2

def row (j : Rows n h) : Base n h :=
  (M n j.1.1.1.val : Base n h) * edge hn S k j.1.1.2 j.1.2 j.2

def column (j : Columns n h) : Base n h :=
  (M n j.1.val : Base n h) * afterCycles hn S k j.1.val j.2

theorem total (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    ∑ j : Start n a k, weight a k S j = n.factorial * Degrees.count n (· ∈ S) := by
  rw [← input_sum a rep type_rep bound]
  simp only [Fintype.sum_sigma, weight]
  refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
  exact (sum_subtype _ (by simp) (fun P => input S P)).symm

theorem choose_grid (hs : ∀ d ∈ S, d < n) :
    (fun i => (weight a k S i : Base n h)) = grouped left (split a k S hn) := by
  funext ⟨b,p⟩
  rw [weight, split_input (factorialGrid hn) hn hs, type_rep, grouped]
  refine sum_bij (fun x _ => ⟨b,p,x⟩) (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ e
    simpa using e
  · rintro ⟨c,q,x⟩ hq
    have e : (⟨c,q⟩ : Start n a k) = ⟨b,p⟩ := (mem_filter.mp hq).2
    cases e
    exact ⟨x,by simp,rfl⟩

theorem join_patterns :
    joined k S hn = grouped right (split a k S hn) := by
  funext ⟨b,x⟩
  rw [joined, empty_eq hn a, mul_sum, grouped]
  refine sum_bij (fun p hp => ⟨b,⟨p,(mem_filter.mp hp).2⟩,x⟩)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩) ?_ ?_ (fun _ _ => rfl)
  · intro p _ q _ e
    simpa using e
  · rintro ⟨c,p,y⟩ hy
    have e : (⟨c,y⟩ : EmptyAt n h) = ⟨b,x⟩ := (mem_filter.mp hy).2
    cases e
    exact ⟨p.val,mem_filter.mpr ⟨mem_univ _,p.property⟩,rfl⟩

theorem choose_rows (wide : degreeCap n + 2*n < h) :
    joined k S hn = grouped Prod.fst (row k S hn) := by
  funext i
  rw [joined, edge_sum hn S k wide, mul_sum, grouped, sum_filter, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_ite_eq', row]

theorem join_cycles : column k S hn = grouped forget (row k S hn) := by
  funext ⟨s,y⟩
  rw [column, ← type_rep s, ← cycle_sum, mul_sum, grouped, sum_filter, Fintype.sum_prod_type,
    Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [forget, Prod.mk.injEq, ite_and, ← ite_sum_zero, Fintype.sum_ite_eq', row, type_rep, mul_sum]

theorem join_types (wide : degreeCap n + 2*n < h) (hs : ∀ d ∈ S, d < n)
    (bound : ∀ d ∈ S, min d (n-1-d) ≤ k) :
    (fun _ => (0 : Base n h)) = grouped Prod.snd (column k S hn) := by
  funext y
  rw [grouped, sum_filter, Fintype.sum_prod_type]
  simp only [column, Fintype.sum_ite_eq']
  have e := type_sum hn S k wide hs bound y
  rw [← sum_coe_sort] at e
  exact e.symm

end GraphCounting.Wilf.Insertion.Strip.Table
