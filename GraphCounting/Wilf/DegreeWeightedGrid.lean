module

public import GraphCounting.Wilf.DegreePatternEdge
public import GraphCounting.Wilf.InsertionStripOrbits

/-! # Evaluating the cost cutoff on the existing grid

For the pattern join the z sum includes every possible edge count.
The remaining degree in the cost variable is strictly below h. We
evaluate the product on the same h points used for the cycle tests
and use orthogonality to sum exactly the requested coefficients.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Fourier
open scoped Classical

variable {n a h : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {A : Type} [CommRing A] [Fact h.Prime]

/-- The orbit factor at z = 1. Both bit values can carry a cost. -/
def scalarOrbit (side : Cycles σ → Bool) (x : Cycles σ → A) (t : A)
    (o : PairOrbit σ) (e : Prop) :=
  t ^ orbitCost side o e * if e then orbitWeight x o else 1

local instance (σ : Equiv.Perm (Fin n)) : Fintype (PairOrbit σ) := Fintype.ofFinite _

private theorem scalar_term (g : Grid h A) (S : Finset ℕ) (x : Cycles σ → ZMod h)
    (t : A) (P : Pattern side a) (f : Assignment P) :
    (∏ o, scalarOrbit side (fun c => g.point (x c)) t o (edgeBits ⟨P,f⟩ o)) *
      filterWeight g S side x =
    t ^ patternCost P *
      ∏ c, gateAt g S side x c (cycleDegree (realize side a ⟨P,f⟩).val c) := by
  rw [← orbit_bits, ← cost_eq P f]
  simp only [scalarOrbit,orbitCost,prod_mul_distrib,prod_pow_eq_pow_sum,orbit_sum,
    ← weight_by_orbit,gateAt,Grid.gate,filterWeight]
  ac_rfl

theorem Prefix.scalar_product (p : Prefix side a) (g : Grid h A)
    (S : Finset ℕ) (x : Cycles σ → ZMod h) (t : A) :
    p.product (scalarOrbit side (fun c => g.point (x c)) t) * filterWeight g S side x =
      ∑ P : Pattern side a with p.accepts P,
        t ^ patternCost P * evaluate P (gateAt g S side x) := by
  rw [Prefix.product_eq,Fintype.sum_sigma,sum_mul,sum_filter]
  refine sum_congr rfl fun P _ => ?_
  by_cases ok : p.accepts P
  · simp only [ok,ite_true,← value_eq,value,mul_sum,sum_mul]
    exact sum_congr rfl fun f _ => scalar_term g S x t P f
  · simp [ok]

/-- Coefficient selection is applied to the whole product. -/
def costMean (g : Grid h A) (L : ℕ) (f : A → A) : A :=
  g.mean fun j => g.test (range (min (L+1) h)) j * f (g.point j)

theorem Prefix.cost_mean (p : Prefix side a) (g : Grid h A) (ha : 0 < a)
    (wide : degreeCap n < h) (S : Finset ℕ) (x : Cycles σ → ZMod h) (L : ℕ) :
    costMean g L (fun t =>
      p.product (scalarOrbit side (fun c => g.point (x c)) t) * filterWeight g S side x) =
      ∑ P : Pattern side a with p.accepts P ∧ patternCost P ≤ L,
        evaluate P (gateAt g S side x) := by
  simp only [costMean,p.scalar_product,mul_sum,← mul_assoc]
  rw [Grid.mean_sum,← filter_filter,sum_filter (fun P => patternCost P ≤ L)]
  refine sum_congr rfl fun P _ => ?_
  have small : patternCost P < h :=
    (cost_bound ⟨0,ha⟩ P).trans_lt ((Nat.two_mul_choose_two n).symm.trans_lt wide)
  rw [Grid.mean_mul,g.degree_test (fun _ e => (lt_min_iff.mp (mem_range.mp e)).2) small]
  simp [lt_min_iff,small,ite_mul]

theorem Table.patternEdge_mean (ha : 0 < a) (k : ℕ) (S : Finset ℕ) (hn : n < h)
    (wide : degreeCap n < h) (b : Table.Sides n) (x : Table.GridAt h b) (p : Prefix b.2 a) :
    (Membership.M n b.1.val : Base n h) * costMean (factorialGrid hn) (n*k) (fun t =>
      p.product (scalarOrbit b.2 (fun c => (factorialGrid hn).point (x c)) t) *
        filterWeight (factorialGrid hn) S b.2 x) =
      Table.patternEdge k S hn b x p := by
  rw [p.cost_mean _ ha wide,Table.patternEdge_eq]

end GraphCounting.Wilf.Insertion.Strip
