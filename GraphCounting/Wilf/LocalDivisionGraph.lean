module

public import GraphCounting.Wilf.LocalDivisionRows
public import GraphCounting.Wilf.LocalDivisionTree
public import GraphCounting.Wilf.ColoringSum

/-! # The graph network of §10.3

Rows split a determinant over the grid, and columns join the cycle types
using fixed colorings. The common boundary consists of a full type and a
full tuple, with the coefficient sum applied only to complete edge values.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Finset Matrix Coloring
open GraphCounting.Wilf.Membership (partitions mem_partitions fixedGraphs M
  burnside_partitions)

abbrev Shape (n : ℕ) := ↥(partitions n)
abbrev Tuple (n : ℕ) (β : Type) := Fin (n+1) → β

variable {n : ℕ} {β A R : Type}

def weight (s : Shape n) := M n s.val * fixedGraphs s.val

theorem total (n : ℕ) : ∑ s : Shape n, weight s = n.factorial * u n :=
  (sum_coe_sort (partitions n) (fun s => M n s * fixedGraphs s)).trans
    (burnside_partitions n).symm

theorem count_le (s : Shape n) (i : ℕ) : s.val.count i ≤ n := by
  obtain ⟨size,pos⟩ := mem_partitions.mp s.property
  apply (Multiset.count_le_card _ _).trans
  simpa only [smul_eq_mul, mul_one, size] using
    Multiset.card_nsmul_le_sum (show ∀ j ∈ s.val, 1 ≤ j from pos)

/-- Multiplicities in order of cycle length, including fixed points. -/
def multiplicity (s : Shape n) (i : Fin n) : Fin (n+1) :=
  ⟨s.val.count (i.val+1), Nat.lt_succ_of_le (count_le s _)⟩

theorem multiplicity_unique : Function.Injective (multiplicity (n := n)) := by
  intro s t e
  apply Subtype.ext
  ext k
  by_cases h : 1 ≤ k ∧ k ≤ n
  · let i : Fin n := ⟨k-1, by omega⟩
    have eq : s.val.count (i.val+1) = t.val.count (i.val+1) :=
      congrArg Fin.val (congrFun e i)
    rwa [show i.val+1 = k by dsimp [i]; omega] at eq
  · have absent (p : Shape n) : k ∉ p.val := by
      intro hk
      obtain ⟨size,pos⟩ := mem_partitions.mp p.property
      exact h ⟨pos k hk, (Multiset.le_sum_of_mem hk).trans_eq size⟩
    rw [Multiset.count_eq_zero_of_notMem (absent s),
      Multiset.count_eq_zero_of_notMem (absent t)]

def rowWords (n : ℕ) (β : Type) :
    Words (Shape n) (Shape n × Tuple n β) β n where
  root := Prod.fst
  word p := List.ofFn p.2
  length _ := List.length_ofFn
  unique := fun _ _ h => Prod.ext (Prod.mk.inj h).1 (List.ofFn_injective (Prod.mk.inj h).2)

def columnWords (hn : 0 < n) (β : Type) :
    Words (Tuple n β) (Shape n × Tuple n β) (Fin (n+1)) (n-1) where
  root := Prod.snd
  word p := List.ofFn (multiplicity p.1)
  length _ := by rw [List.length_ofFn]; omega
  unique := fun _ _ h =>
    Prod.ext (multiplicity_unique (List.ofFn_injective (Prod.mk.inj h).2)) (Prod.mk.inj h).1

variable [CommRing A]

/-- Factors in (10.1), specialized to marker one. -/
structure Factors (n : ℕ) (β A : Type) where
  normal : A
  kernel : Fin (n+1) → β → Fin (n+1) → A
  outside : ℕ → A
  symbol : ℕ → β → A

namespace Factors

variable (F : Factors n β A)

def rows (s : Shape n) (i : Fin (n+1)) (t : β) (j : Fin (n+1)) :=
  cycleProduct (fun r => F.symbol r t) s.val * F.kernel i t j

def kernelDet (y : Tuple n β) :=
  F.normal^(n+1) * (chosenRows F.kernel y).det

def cycle (y : Tuple n β) (r : ℕ) :=
  F.outside r * ∏ i, F.symbol r (y i)

/-- Each cell is one wire of Figure 10.1. -/
def cell (p : Shape n × Tuple n β) :=
  (M n p.1.val : A) * (cycleProduct F.outside p.1.val *
    (F.normal^(n+1) * (chosenRows (F.rows p.1) p.2).det))

private theorem cycleProduct_eq (g : ℕ → A) (s : Multiset ℕ) :
    cycleProduct g s = ∏ i, g (s.toList.get i) := by
  change cycleProduct g s = ∏ i, (g ∘ s.toList.get) i
  rw [← List.prod_ofFn, ← List.map_ofFn, List.ofFn_get]
  exact congrArg (cycleProduct g) s.coe_toList.symm

/-- Extract the grid kernel from every chosen row. -/
theorem cell_separated (s : Shape n) (y : Tuple n β) :
    F.cell (s,y) =
      (M n s.val : A) * (F.kernelDet y * cycleProduct (F.cycle y) s.val) := by
  unfold cell rows
  simp only [kernelDet, cycle, cycleProduct_eq]
  exact congrArg ((M n s.val : A) * ·) (separate_cycles F.normal
    (fun k => F.outside (s.val.toList.get k)) F.kernel
    (fun k => F.symbol (s.val.toList.get k)) y)

variable [Fintype β]

def determinant (s : Shape n) :=
  cycleProduct F.outside s.val * (meanRows F.normal (F.rows s)).det

def initial (s : Shape n) := (M n s.val : A) * F.determinant s

theorem row_sum : F.initial = grouped (rowWords n β).root F.cell := by
  funext s
  change F.initial s = grouped Prod.fst F.cell s
  rw [grouped, sum_filter, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_ite_eq', initial, determinant, det_meanRows, cell, mul_sum]

variable [DecidableEq β]

/-- Evaluating a row prefix uses one determinant and the already chosen
normalizing factors. -/
theorem row_value (s : Shape n) (w : List β) (hw : w.length ≤ n+1) :
    (rowWords n β).value F.cell s w =
      (M n s.val : A) * (cycleProduct F.outside s.val *
        (F.normal^w.length * (partialRows F.normal (F.rows s) w).det)) := by
  simp only [Words.value, Words.tag, rowWords, grouped, sum_filter, Fintype.sum_prod_type_right,
    Prod.mk.injEq, ite_and, Fintype.sum_ite_eq', det_partialRows _ _ _ hw,
    cell, mul_sum, mul_ite, mul_zero]

/-- The single list of colors in §10.1 works for every cycle length. -/
def HasColors : Prop :=
  ∀ y : Tuple n β, ∃ (κ : Type) (_ : Fintype κ) (w : κ → A),
    ∀ r, 0 < r → r ≤ n → F.cycle y r = ∑ a, w a ^ r

theorem column_sum (hn : 0 < n) (hL : (n.factorial : A) = 0) (palette : F.HasColors) :
    (fun _ : Tuple n β => (0 : A)) = grouped (columnWords hn β).root F.cell := by
  funext y
  obtain ⟨κ,finite,w,colors⟩ := palette y
  have eq (s : Shape n) :
      cycleProduct (F.cycle y) s.val = cycleProduct (fun r => ∑ a, w a ^ r) s.val := by
    obtain ⟨size,pos⟩ := mem_partitions.mp s.property
    apply congrArg Multiset.prod
    exact Multiset.map_congr rfl fun r hr =>
      colors r (pos r hr) ((Multiset.le_sum_of_mem hr).trans_eq size)
  change 0 = grouped Prod.snd F.cell y
  rw [grouped, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_ite_eq', cell_separated, eq]
  have vanish := Coloring.sum_zero w hL
  rw [← sum_coe_sort] at vanish
  calc
    0 = F.kernelDet y * ∑ s : Shape n,
          (M n s.val : A) * cycleProduct (fun r => ∑ a, w a ^ r) s.val := by rw [vanish, mul_zero]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The row and column trees share exactly the full cells. -/
def stage (hn : 0 < n) (hL : (n.factorial : A) = 0) (palette : F.HasColors) :
    Stage F.initial (fun _ : Tuple n β => (0 : A)) :=
  ((rowWords n β).tree F.row_sum).stage.connect
    ((columnWords hn β).tree (F.column_sum hn hL palette)).stage.reverse

variable [CommRing R]

/-- Summing coefficients is applied to each complete edge, after the
multiplicity has been included. -/
def network (hn : 0 < n) (hL : (n.factorial : A) = 0) (palette : F.HasColors)
    (ρ : R →+ ZMod n.factorial) (one : ρ 1 = 1) (extract : A →+ R)
    (fixed : ∀ s, extract (F.determinant s) = fixedGraphs s.val) : Network :=
  Stage.network (Nat.factorial_pos n) ρ one (F.stage hn hL palette) extract weight
    (fun s => by rw [initial, ← nsmul_eq_mul, map_nsmul, fixed, nsmul_eq_mul,
      weight, Nat.cast_mul]) (fun _ => map_zero _)

end Factors

end GraphCounting.Wilf.LocalDivision.Unrestricted
