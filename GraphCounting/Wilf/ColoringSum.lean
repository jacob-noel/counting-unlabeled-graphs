module

public import GraphCounting.Wilf.Membership.Burnside
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The weighted coloring sum in Lemma 10.1

The colors may be arbitrarily numerous. A single weight function works
for every cycle length, and the whole orbit of each coloring contributes
n! times one weight. Computation of power sums can be done separately.
-/

@[expose] public section

namespace GraphCounting.Wilf.Coloring

open Equiv MulAction Finset GraphCounting.Wilf.Membership
open scoped Classical

variable {A : Type} [CommRing A]

/-- The fixed-point sum of any invariant weight is the order of the group
times the sum of the orbit weights. The first coordinate of the Burnside
bijection remembers the orbit of the point. -/
theorem weighted_burnside {G X : Type} [Group G] [Fintype G] [Fintype X] [DecidableEq X] [MulAction G X]
    (W : X → A) (inv : ∀ g : G, ∀ x, W (g • x) = W x) :
    (∑ g : G, ∑ x : fixedBy X g, W x.val) =
      (Fintype.card G : A) * ∑ q : Quotient (orbitRel G X), W q.out := by
  let weight : Quotient (orbitRel G X) → A := Quotient.lift W fun x y h => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp ((orbitRel_apply).mp h)
    exact inv g y
  have eq (q : Quotient (orbitRel G X)) : W q.out = weight q := by
    exact (congrArg weight (Quotient.out_eq q))
  let e := sigmaFixedByEquivOrbitsProdGroup G X
  calc
    _ = ∑ p : (Σ g : G, fixedBy X g), W p.2.val := (Fintype.sum_sigma _).symm
    _ = ∑ p : Quotient (orbitRel G X) × G, weight p.1 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_prod_type, eq, mul_sum]

variable {n : ℕ} {κ : Type}

local instance relabel : MulAction (Perm (Fin n)) (Fin n → κ) where
  smul σ c := c ∘ σ.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem constant_on_cycle {σ : Perm (Fin n)}
    (c : fixedBy (Fin n → κ) σ) (i : Fin n) : c.val (classOf σ i).out = c.val i := by
  have step (x : Fin n) : c.val (σ x) = c.val x := by
    have he : c.val ∘ σ.symm = c.val := c.property
    simpa using (congrFun he (σ x)).symm
  have powers (j : ℕ) (x : Fin n) : c.val ((σ^j) x) = c.val x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, step, ih]
  obtain ⟨j, _, hj⟩ := phase_exists (classOf σ i) i rfl
  exact (powers j _).symm.trans (congrArg c.val hj)

private noncomputable def assign (σ : Perm (Fin n)) : (Cycles σ → κ) ≃ fixedBy (Fin n → κ) σ where
  toFun c := ⟨fun i => c (classOf σ i), by
    change (fun i => c (classOf σ (σ.symm i))) = _
    funext i
    exact congrArg c (by simpa using (classOf_apply σ (σ.symm i)).symm)⟩
  invFun c C := c.val C.out
  left_inv c := funext fun C => congrArg c (classOf_out σ C)
  right_inv c := Subtype.ext (funext (constant_on_cycle c))

/-- A product indexed by the full type, including one-cycles. -/
def cycleProduct (H : ℕ → A) (s : Multiset ℕ) := (s.map H).prod

variable [Fintype κ]

theorem fixed_weight (w : κ → A) (σ : Perm (Fin n)) :
    cycleProduct (fun r => ∑ a, w a ^ r) (fullType σ) =
      ∑ c : fixedBy (Fin n → κ) σ, ∏ i, w (c.val i) := by
  simp only [cycleProduct, fullType, Multiset.map_map, Function.comp_def]
  change (∏ C : Cycles σ, ∑ a, w a ^ cycleLen C) = _
  rw [Fintype.prod_sum (κ := fun _ => κ)]
  refine Fintype.sum_equiv (assign σ) _ _ fun c => ?_
  change _ = ∏ i, w (c (classOf σ i))
  rw [← prod_fiberwise univ (classOf σ) (fun i => w (c (classOf σ i)))]
  refine prod_congr rfl fun C _ => ?_
  rw [prod_congr rfl (g := fun _ => w (c C))
    (fun i hi => by rw [(mem_filter.mp hi).2]), prod_const]
  congr 1
  unfold cycleLen vertices
  congr 1
  ext i
  simp

/-- Equation (10.3). Restricting the available colors amounts to taking a
subtype as the palette. No operation here divides by a group order in A. -/
theorem sum_zero (w : κ → A) (hL : (n.factorial : A) = 0) :
    ∑ s ∈ partitions n, (M n s : A) * cycleProduct (fun r => ∑ a, w a ^ r) s = 0 := by
  let W (c : Fin n → κ) := ∏ i, w (c i)
  have inv (σ : Perm (Fin n)) (c : Fin n → κ) : W (σ • c) = W c :=
    σ.symm.prod_comp (fun i => w (c i))
  have h := weighted_burnside W inv
  rw [Fintype.card_perm, Fintype.card_fin, hL, zero_mul] at h
  have grouped := sum_fullType n (cycleProduct (fun r => ∑ a, w a ^ r))
  simp only [fixed_weight, nsmul_eq_mul] at grouped
  exact grouped.symm.trans h

end GraphCounting.Wilf.Coloring
