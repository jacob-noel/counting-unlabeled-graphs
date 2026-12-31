module

import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial

/-! # The finite grid in §9.3

Integer exponents act on the residue indexing a point. This lets negative
powers of a grid point be evaluated without division in the target.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Finset Polynomial

structure Grid (h : ℕ) [Fact h.Prime] (A : Type) [CommRing A] where
  point : ZMod h → A
  normal : A
  at_zero : point 0 = 1
  at_add : ∀ i j, point (i+j) = point i * point j
  sum_zero : ∑ i, point i = 0
  normalize : normal * (h : A) = 1

variable {h : ℕ} [Fact h.Prime]

namespace Grid

variable {A B : Type} [CommRing A] [CommRing B]

def map (g : Grid h A) (f : A →+* B) : Grid h B where
  point i := f (g.point i)
  normal := f g.normal
  at_zero := by rw [g.at_zero, map_one]
  at_add i j := by rw [g.at_add, map_mul]
  sum_zero := by rw [← map_sum, g.sum_zero, map_zero]
  normalize := by simpa using congrArg f g.normalize

def mean (g : Grid h A) (f : ZMod h → A) := g.normal * ∑ j, f j

theorem orthogonal (g : Grid h A) (e : ZMod h) :
    g.mean (fun i => g.point (i*e)) = if e = 0 then 1 else 0 := by
  by_cases he : e = 0
  · simp [he, mean, g.at_zero, ZMod.card, nsmul_eq_mul, g.normalize]
  · have perm : ∑ i, g.point (i*e) = ∑ i, g.point i :=
      Equiv.sum_comp (Equiv.mulRight₀ e he) g.point
    rw [mean, perm, g.sum_zero, mul_zero, ite_eq_right he]

theorem power (g : Grid h A) (j : ZMod h) (m : ℕ) :
    g.point j ^ m = g.point (j * m) := by
  induction m with
  | zero => simp [g.at_zero]
  | succ m ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, g.at_add]

theorem mean_sum (g : Grid h A) {ι : Type} (s : Finset ι) (f : ZMod h → ι → A) :
    g.mean (fun j => ∑ i ∈ s, f j i) = ∑ i ∈ s, g.mean (fun j => f j i) := by
  simp only [mean]
  rw [sum_comm, mul_sum]

theorem mean_mul (g : Grid h A) (f : ZMod h → A) (c : A) :
    g.mean (fun j => f j * c) = g.mean f * c := by
  rw [mean, mean, ← sum_mul, mul_assoc]

end Grid

def modulus (L h : ℕ) := ∑ i ∈ range h, (X : (ZMod L)[X]) ^ i

abbrev Ring (L h : ℕ) := AdjoinRoot (modulus L h)

variable (L : ℕ)

def root (h : ℕ) : Ring L h := AdjoinRoot.root _

theorem root_sum (h : ℕ) : ∑ i ∈ range h, root L h ^ i = 0 := by
  have eq := AdjoinRoot.mk_self (f := modulus L h)
  unfold root
  simp_rw [← AdjoinRoot.mk_X, ← _root_.map_pow]
  rw [← _root_.map_sum]
  exact eq

theorem root_order (h : ℕ) : root L h ^ h = 1 := by
  apply sub_eq_zero.mp
  rw [← geom_sum_mul, root_sum, zero_mul]

theorem periodic (h k : ℕ) : root L h ^ (k % h) = root L h ^ k := by
  calc
    _ = root L h ^ (k % h + h * (k / h)) := by
      rw [pow_add, pow_mul, root_order, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem sum_points (h : ℕ) [Fact h.Prime] :
    ∑ i : ZMod h, root L h ^ i.val = 0 := by
  rw [← (ZMod.finEquiv h).toEquiv.sum_comp]
  have eq (i : Fin h) : ((ZMod.finEquiv h).toEquiv i).val = i.val := by
    cases h with
    | zero => exact Fin.elim0 i
    | succ h => rfl
  simp only [eq]
  exact (Fin.sum_univ_eq_sum_range (fun i => root L h ^ i) h).trans (root_sum L h)

/-- Take the normalizing factor modulo L before entering the quotient. -/
def grid (hc : h.Coprime L) : Grid h (Ring L h) where
  point j := root L h ^ j.val
  normal := AdjoinRoot.of _ ((h : ZMod L)⁻¹)
  at_zero := by simp
  at_add i j := by rw [ZMod.val_add, periodic, pow_add]
  sum_zero := sum_points L h
  normalize := by
    have he := congrArg (AdjoinRoot.of (modulus L h)) (ZMod.coe_mul_inv_eq_one h hc)
    rw [mul_comm]
    simpa using he

def factorialGrid {n : ℕ} (hn : n < h) : Grid h (Ring n.factorial h) :=
  grid _ ((Fact.out : h.Prime).coprime_factorial_of_lt hn)

/-- Constant coefficient in the monic remainder basis. -/
def project (h : ℕ) [Fact h.Prime] : Ring L h →+ ZMod L :=
  ((lcoeff (ZMod L) 0).comp (AdjoinRoot.modByMonicHom
    (monic_geom_sum_X (Fact.out : h.Prime).ne_zero))).toAddMonoidHom

theorem project_one (h : ℕ) [Fact h.Prime] : project L h 1 = 1 := by
  nontriviality (ZMod L)
  have hm : (modulus L h).Monic := monic_geom_sum_X (Fact.out : h.Prime).ne_zero
  have one : (modulus L h).coeff 1 = 1 := by
    simp [modulus, coeff_X_pow, (Fact.out : h.Prime).one_lt]
  have hd : (1 : (ZMod L)[X]).degree < (modulus L h).degree := by
    rw [degree_one]
    exact lt_of_lt_of_le (by simp : (0 : WithBot ℕ) < ↑(1 : ℕ))
      (le_degree_of_ne_zero (by rw [one]; exact one_ne_zero))
  change (AdjoinRoot.modByMonicHom hm 1).coeff 0 = 1
  rw [← map_one (AdjoinRoot.mk (modulus L h)), AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr hd]
  simp

end GraphCounting.Wilf.Fourier
