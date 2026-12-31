module

public import GraphCounting.Wilf.MarkerTable
public import GraphCounting.Wilf.PaddingQueries

/-! # Fixed sums and products in the class calculation

The class totals and the exponent are unary. The products of factorials
and powers used to clear the centralizer denominators stay binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {Y : Type} {src : Y ↪ List Bool}

section Fixed

variable {α : Type} {a : Y → α → ℕ}

theorem sum_poly (t : Finset α) (ha : ∀ i, ComputableInPolyTime (fun y => a y i) src encUnary) :
    ComputableInPolyTime (fun y => ∑ i ∈ t, a y i) src encUnary := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0
  | @insert i t h ih =>
    simp only [sum_insert h]
    exact unary_add' (ha i) ih

theorem binary_prod_poly (t : Finset α) (ha : ∀ i, ComputableInPolyTime (fun y => a y i) src encNat) :
    ComputableInPolyTime (fun y => ∏ i ∈ t, a y i) src encNat := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const 1
  | @insert i t h ih =>
    simp only [prod_insert h]
    exact binary_mul' (ha i) ih

end Fixed

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {S q : Y → ι → ℕ} {A : Y → ι × ι → ℕ}

omit [LinearOrder ι] in
theorem volume_poly (hq : ∀ i, ComputableInPolyTime (fun y => q y i) src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun y => S y i) src encUnary) :
    ComputableInPolyTime (fun y => volume (q y) (S y)) src encUnary :=
  sum_poly univ (a := fun y i => q y i * S y i) fun i => unary_mul' (hq i) (hs i)

theorem code_poly (hq : ∀ i, ComputableInPolyTime (fun y => q y i) src encUnary)
    (ha : ∀ i, ComputableInPolyTime (fun y => A y i) src encUnary) :
    ComputableInPolyTime (fun y => code (q y) (A y)) src encUnary :=
  sum_poly (triangle ι) (a := fun y i => weight (q y) i * A y i) fun i =>
    unary_mul' (Padding.gcd_poly (hq i.1) (hq i.2)) (ha i)

end GraphCounting.Wilf.Markers
