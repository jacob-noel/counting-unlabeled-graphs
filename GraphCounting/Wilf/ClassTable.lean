module

public import GraphCounting.Complexity.BatchList
public import GraphCounting.Wilf.QueryShifts
public import GraphCounting.Wilf.IncidenceList
public import GraphCounting.Wilf.UnaryTuple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import Mathlib.Algebra.BigOperators.Field

/-! # The whole class table in Lemma 4.2

The indices are the two class vectors and the upper triangle, with no
free entries below the diagonal. A row returns the numerator of (4.1)
over the product of the class factorials. The denominators depend only
on the indices, so they are known before querying the capped sum.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Markers.ClassTable

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev Coordinate (ι : Type) [LinearOrder ι] :=
  ι ⊕ ι ⊕ {a : ι × ι // a.1 ≤ a.2}

abbrev Index (ι : Type) [LinearOrder ι] := Coordinate ι → ℕ

def totals (v : Index ι) (i : ι) := v (.inl i)
def counts (v : Index ι) (i : ι) := v (.inr (.inl i))

def matrix (v : Index ι) (a : ι × ι) :=
  if h : a.1 ≤ a.2 then v (.inr (.inr ⟨a,h⟩)) else 0

def numerator (v : Index ι) := cell (totals v) (counts v) (matrix v)
def denominator (v : Index ι) := ∏ i, (totals v i).factorial

theorem denominator_pos (v : Index ι) : 0 < denominator v :=
  prod_pos fun _ _ => Nat.factorial_pos _

/-- The integer in the batch and its denominator represent exactly (4.1). -/
theorem mass (v : Index ι) :
    (numerator v : ℚ) / denominator v =
      ∑ f ∈ tuples (totals v) (counts v) with ∀ a ∈ triangle ι, entry f a = matrix v a,
        ∏ i, (1 : ℚ) / z (f i) := by
  rw [numerator, cell, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun f hf => ?_
  have identity := tuple_mass (mem_filter.mp hf).1
  have nz := (denominator_pos v).ne'
  unfold denominator at nz
  have valid := right_ne_zero_of_mul (identity.symm ▸ nz)
  rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr nz) (Nat.cast_ne_zero.mpr valid)).mpr
  rw [one_mul, ← Nat.cast_mul, identity]
  rfl

theorem denominator_time :
    ComputableInPolyTime (denominator (ι := ι)) (encPi encUnary) encNat :=
  binary_prod_poly univ (a := fun v i => (totals v i).factorial)
    (fun i => binary_factorial.comp (pi_apply (Index := Coordinate ι) encUnary (.inl i)))

/-- The very same cell decoder and inclusion-exclusion as for the
incidence counts. All class totals and counts fit below one common bound. -/
theorem row :
    Nonempty (Batch (encPi (Index := Coordinate ι) encUnary) encUnary numerator
      (Function.uncurry Capped.count ∘ UnaryPair.unpack)) := by
  let d (v : Index ι) := (∑ i, v i) + 1
  have pos : ∀ v, 0 < d v := fun _ => Nat.succ_pos _
  have le (v : Index ι) (i : Coordinate ι) : v i ≤ Query.boxBound (d v) := by
    apply le_trans (show v i ≤ d v from
      (single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ _))
    exact (Nat.le_self_pow (by decide : 102 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by unfold Query.boxConstant; omega))
  have ha (a : ι × ι) :
      ComputableInPolyTime (fun v : Index ι => matrix v a) (encPi encUnary) encUnary := by
    by_cases h : a.1 ≤ a.2
    · simp only [matrix, dite_eq_left h]
      exact pi_apply encUnary _
    · simp only [matrix, dite_eq_right h]
      exact const 0
  obtain ⟨r,_⟩ := Query.cell_batch (S := totals) (K := counts) (A := matrix) (ok := fun _ => True)
    (fun i => pi_apply (Index := Coordinate ι) encUnary (.inl i)) (fun i => pi_apply (Index := Coordinate ι) encUnary (.inr (.inl i)))
    ha pos (fun v _ i => le v (.inl i)) (fun v _ i => le v (.inr (.inl i)))
  exact ⟨UnaryPair.batch r⟩

/-- Totals at most B force both the counts and the entire upper
triangle into the same box of side B²+1. -/
theorem support {v : Index ι} {B : ℕ} (bound : ∀ i, totals v i ≤ B)
    (hne : numerator v ≠ 0) (i : Coordinate ι) : v i ≤ B^2 := by
  obtain ⟨f,hf,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨types,entries⟩ := mem_filter.mp hf
  have le : B ≤ B^2 := Nat.le_self_pow (by decide) _
  rcases i with j | j | ⟨a,h⟩
  · exact (bound j).trans le
  · obtain ⟨sum,card,parts⟩ := mem_tuples.mp types j
    have count := two_mul_card_le parts
    rw [sum,card] at count
    exact le_trans (show counts v j ≤ totals v j by omega) ((bound j).trans le)
  · have eq := entries a (mem_triangle.mpr h)
    simpa only [eq, matrix, dite_eq_left h] using entry_bound bound types a

/-- Lemma 4.2 on any finite coordinate box. For all class totals at
most B one can take a common cap of B², by `entry_bound` and the fact
that every part is positive. Each index occurs exactly once. -/
theorem full_table (ι : Type) [Fintype ι] [LinearOrder ι] :
    ∃ rows : ℕ → List (Index ι),
      ComputableInPolyTime rows encUnary (encList (encPi encUnary)) ∧
      (∀ b, (rows b).Nodup ∧ ∀ v, v ∈ rows b ↔ ∀ i, v i ≤ b) ∧
      (∀ b v, (∀ i, totals v i ≤ b) → v ∉ rows (b^2) → numerator v = 0) ∧
      ComputableInPolyTime (fun b => (rows b).map denominator) encUnary (encList encNat) ∧
      Nonempty (BatchList encUnary encUnary (fun b => (rows b).map numerator)
        (Function.uncurry Capped.count ∘ UnaryPair.unpack)) := by
  obtain ⟨rows,time,spec⟩ := IncidenceList.enumerateBox (ι := Coordinate ι)
    (size := fun b => b+1) (test := fun _ _ => true)
    (unary_add' id' (const 1)) (const true)
  obtain ⟨r⟩ := row (ι := ι)
  have mem (b v) : v ∈ rows b ↔ ∀ i, v i ≤ b := by
    rw [← List.mem_toFinset, (spec b).2]
    simp [Fintype.mem_piFinset]
  refine ⟨rows,time,fun b => ⟨(spec b).1, mem b⟩, ?_,
    (map denominator_time).comp time, ⟨r.rows time⟩⟩
  intro b v bound outside
  by_contra hne
  exact outside ((mem _ _).mpr (support bound hne))

end GraphCounting.Wilf.Markers.ClassTable
