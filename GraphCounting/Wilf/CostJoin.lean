module

public import GraphCounting.Wilf.DegreeFilters
public import GraphCounting.Wilf.InsertionSubstitution

/-! # Joining the side and grid point of a cycle

The degree filter acts on the complete series of a single cycle. The
coefficient of a selected degree is computed over the original ring.
Only its monomial in the cost variable depends on the side.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf

open Finset LocalDivision.Unrestricted

variable {A B : Type} [CommRing A] [CommRing B]
  {h D n L : ℕ} [Fact h.Prime] {z : A}

namespace Coloring

private theorem map_inverse (f : A →+* B) {a : A} (ha : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨u,rfl⟩ := ha
  change f (Ring.inverse ↑u) = Ring.inverse ↑(Units.map f.toMonoidHom u)
  rw [Ring.inverse_unit, Ring.inverse_unit]
  rfl

/-- Specializing to a ring of Laurent polynomials does not alter the
untwisted coefficients. The inverses used here are all of units. -/
theorem map_series (g : Fourier.Grid h A) (f : A →+* B) (hz : IsNilpotent z)
    (y : Tuple n (ZMod h)) {r : ℕ} (hr : 0 < r) (x : A) :
    f (series g z y r x) = series (g.map f) (f z) y r (f x) := by
  have nil : IsNilpotent (x*z^r) := by
    obtain ⟨k, hk⟩ := hz.pow_of_pos hr.ne'
    exact ⟨k, by rw [mul_pow, hk, mul_zero]⟩
  have unit (a : A) : IsUnit (1-x*z^r*a) := by
    obtain ⟨k,hk⟩ := nil
    exact IsNilpotent.isUnit_one_sub ⟨k, by rw [mul_pow, hk, zero_mul]⟩
  simp only [series, map_mul, map_prod, map_inverse f (nil.pow_of_pos (by decide : (2 : ℕ) ≠ 0)).isUnit_one_add,
    Fourier.rowFactor, map_inverse f (unit _), map_sub, map_add, map_one, map_pow, Fourier.Grid.map]

variable (g : Fourier.Grid h A)

def select (S : Finset ℕ) (F : ℕ → A → A) (r : ℕ) (q : A) :=
  g.mean fun j => g.test S j * F r (g.point j * q)

/-- A twist by q multiplies the degree-s coefficient by q^s. -/
theorem Palette.twist {F : ℕ → A → A} (p : Palette z F)
    (hz : z^(D+1) = 0) (wide : D < h) {S : Finset ℕ} (hs : ∀ s ∈ S, s < h)
    {r : ℕ} (hr : 0 < r) (q : A) :
    select g S F r q = ∑ s ∈ S, q^s * select g {s} F r 1 := by
  obtain ⟨κ, _, d, w, expansion⟩ := p
  have one (s : ℕ) (hs' : s ∈ S) :
      select g {s} F r 1 = ∑ a with d a = s, (z^(d a) * w a)^r := by
    have h₁ : ∀ i ∈ ({s} : Finset ℕ), i < h := by simpa using hs s hs'
    simpa only [select, mem_singleton, one_pow, one_mul] using
      filter_palette g d w hz wide h₁ hr (expansion r hr) 1
  rw [show select g S F r q = _ from filter_palette g d w hz wide hs hr (expansion r hr) q]
  rw [sum_congr rfl (g := fun s => q^s * ∑ a with d a = s, (z^(d a) * w a)^r)
    (fun s h => congrArg (q^s * ·) (one s h))]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [eq_comm]

theorem select_map (f : A →+* B) (hz : IsNilpotent z) (S : Finset ℕ)
    (y : Tuple n (ZMod h)) {r : ℕ} (hr : 0 < r) :
    select (g.map f) S (series (g.map f) (f z) y) r 1 =
      f (select g S (series g z y) r 1) := by
  simp only [select, Fourier.Grid.mean, Fourier.Grid.test, Fourier.Grid.map, mul_one, map_mul,
    map_sum, map_series g f hz y hr]

end Coloring

namespace Insertion.Cost

open LaurentPolynomial Coloring

variable (g : Fourier.Grid h A) (y : Tuple n (ZMod h))

def joined (S : Finset ℕ) (z : A) (r : ℕ) : LaurentPolynomial A :=
  ∑ b, T (base n r b : ℤ) *
    select (g.map C) (sideSet n S b) (series (g.map C) (C z) y) r (T (twist r b))

def weight (z : A) (r s : ℕ) := select g {s} (series g z y) r 1

/-- The last display in §11.3. Each selected degree contributes to
exactly one of the two sides, including at the midpoint. -/
theorem join_cycle (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (pos : 0 < L) (char : (L : A) = 0)
    {S : Finset ℕ} (hs : ∀ s ∈ S, s < n) {r : ℕ} (hr : 0 < r) :
    joined g y S z r = ∑ s ∈ S, C (weight g y z r s) * T (↑(r * min s (n-1-s))) := by
  have nil : (C z : LaurentPolynomial A) ^ (D+1) = 0 := by rw [← map_pow, hz, map_zero]
  have hl : (L : LaurentPolynomial A) = 0 := by rw [← map_natCast C, char, map_zero]
  have pal := series_palette (g.map C) nil pos hl y
  rw [joined, ← sum_fiberwise S (high n)]
  refine sum_congr rfl fun b _ => ?_
  have small (s : ℕ) (mem : s ∈ sideSet n S b) :=
    lt_trans (hs s (mem_filter.mp mem).1) hn
  rw [pal.twist (g.map C) nil wide small hr, mul_sum]
  refine sum_congr rfl fun s mem => ?_
  obtain ⟨mem, hside⟩ := mem_filter.mp mem
  rw [select_map g C (show IsNilpotent z from ⟨_,hz⟩) _ _ hr,
    ← mul_assoc, charge_weight (hs s mem), ← hside, charge_high, mul_comm]
  rfl

/-- Forgetting the cost on a single cycle recovers its ordinary filter. -/
theorem sum_weight (S : Finset ℕ) (z : A) (r : ℕ) :
    ∑ s ∈ S, weight g y z r s = select g S (series g z y) r 1 := by
  simp only [weight, select, Fourier.Grid.test, sum_singleton, sum_mul,
    Fourier.Grid.mean_sum]

end Insertion.Cost
end GraphCounting.Wilf
