module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The saving on one column

The exponent is 23/24. After raising the inverse odds to the remaining
power 1/24 the cube in the block-size rule becomes an eighth power.
This gives the same linear estimate for large and small blocks.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Real

/-- One weight per column mask, merging all singleton masks into a star. -/
def Z {A : Type} [CommRing A] (a : ℕ) (t : A) := (1+t)^a - ((a-1 : ℕ) : A)*t

def theta : ℝ := 23 / 24

/-- The only consequences of the block-size rule used for (11.5). -/
structure Window (a : ℕ) (t : ℝ) : Prop where
  two : 2 ≤ a
  pos : 0 < t
  unit : t ≤ 1
  cubic : t⁻¹ ≤ ((a:ℝ)+1)^3
  large : 3 ≤ a → t * (a:ℝ)^3 ≤ 2

namespace Window

variable {a : ℕ} {t : ℝ} (h : Window a t)
include h

theorem ratio : t^theta ≤ (1+a/8)*t := by
  have ht := h.pos
  rw [← div_le_iff₀ h.pos]
  calc
    t^theta / t = (t⁻¹) ^ ((1:ℝ)/24) := by
      rw [inv_rpow h.pos.le, ← rpow_neg h.pos.le, show -(1/24:ℝ) = theta-1 by
        norm_num [theta], rpow_sub h.pos, rpow_one]
    _ ≤ (((a:ℝ)+1)^3) ^ ((1:ℝ)/24) := rpow_le_rpow (by positivity) h.cubic (by norm_num)
    _ = (1+(a:ℝ))^((1:ℝ)/8) := by
      rw [← rpow_natCast_mul (by positivity), add_comm (a : ℝ) 1]
      norm_num
    _ ≤ 1 + a/8 := by
      have b := rpow_one_add_le_one_add_mul_self
        (show -1 ≤ (a:ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) a)])
        (show 0 ≤ (1:ℝ)/8 by norm_num) (by norm_num)
      linarith

theorem large_small (ha : 3 ≤ a) : (a:ℝ)^2 * t^theta ≤ 1 := by
  have h3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have big := h.large ha
  calc
    _ ≤ (a:ℝ)^2 * ((1+a/8)*t) := mul_le_mul_of_nonneg_left h.ratio (by positivity)
    _ ≤ 1 := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith [mul_le_mul_of_nonneg_left big (show 0 ≤ 1+(a:ℝ)/8 by positivity)]

theorem weighted : (a:ℝ) * t^theta ≤ 2 := by
  rcases h.two.eq_or_lt with eq | lt
  · rw [← eq]
    have := rpow_le_one h.pos.le h.unit (show 0 ≤ theta by norm_num [theta])
    norm_num
    linarith
  · have ge : (3:ℝ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    have hp := rpow_nonneg h.pos.le theta
    have sq : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right sq hp).trans
      ((h.large_small lt).trans (by norm_num))

omit h in
private theorem binomial_tail {u : ℝ} (hu : 0 ≤ u) (ha : 3 ≤ a)
    (tiny : (a:ℝ)^2 * u ≤ 1) :
    (1+u)^a ≤ 1 + a*u + u := by
  have ge : (3:ℝ) ≤ a := by exact_mod_cast ha
  have le : (a:ℝ)*u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (a:ℝ) ≤ (a:ℝ)^2) hu).trans tiny
  have tail := abs_exp_sub_one_sub_id_le (show |(a:ℝ)*u| ≤ 1 by
    rw [abs_of_nonneg (by positivity)]; exact le)
  calc
    _ ≤ (exp u)^a := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp u) _
    _ = exp (a*u) := (exp_natCast_mul _ _).symm
    _ ≤ 1 + a*u + u := by
      nlinarith [(abs_le.mp tail).2, mul_le_mul_of_nonneg_right tiny hu]

theorem sparse (ha : 3 ≤ a) : Z a (t^theta) ≤ ((1+t)^theta)^a := by
  have ge : (3:ℝ) ≤ a := by exact_mod_cast ha
  have ht := h.pos
  have tail := binomial_tail (rpow_nonneg ht.le theta) ha (h.large_small ha)
  have coeff : 2 + (a:ℝ)/4 ≤ theta*a := by unfold theta; linarith
  rw [Z, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one,
    ← rpow_mul_natCast (by positivity)]
  calc
    _ ≤ 1 + 2*t^theta := by linarith
    _ ≤ 1 + (theta*a)*t := by nlinarith [h.ratio, mul_le_mul_of_nonneg_right coeff ht.le]
    _ ≤ (1+t)^(theta*(a:ℝ)) :=
      one_add_mul_self_le_rpow_one_add (by linarith) (by unfold theta; linarith)

omit h in
private theorem chord (ht : 0 ≤ t) (le : t ≤ 1) :
    1 + 3*t/4 ≤ (1+t)^((11:ℝ)/12) := by
  have slope : (7:ℝ)/4 ≤ (2:ℝ)^((11:ℝ)/12) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) (by positivity)
    rw [← rpow_mul_natCast (by norm_num),
      show (11:ℝ)/12 * (↑(12:ℕ):ℝ) = ↑(11:ℕ) by norm_num, rpow_natCast]
    norm_num
  have convex := (concaveOn_rpow (p := (11:ℝ)/12) (by norm_num) (by norm_num)).2
    (show (1:ℝ) ∈ Set.Ici 0 from zero_le_one)
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num)
    (sub_nonneg.mpr le) ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, one_rpow, mul_one, show 1-t+t*(2:ℝ) = 1+t by ring] at convex
  linarith [mul_le_mul_of_nonneg_left slope ht]

omit h in
private theorem square_le (ht : 0 < t) (le : t ≤ 1) : (t^theta)^2 ≤ (t + t^2)/2 := by
  calc
    _ = t^(theta*(↑(2:ℕ) : ℝ)) := (rpow_mul_natCast ht.le _ _).symm
    _ ≤ t^(1+(1:ℝ)/2) := rpow_le_rpow_of_exponent_ge ht le (by norm_num [theta])
    _ = t*√t := by rw [rpow_add ht, rpow_one, sqrt_eq_rpow]
    _ ≤ _ := by nlinarith [sq_sqrt ht.le, mul_nonneg ht.le (sq_nonneg (√t - 1))]

theorem dense (eq : a = 2) : Z a (t^theta) ≤ ((1+t)^theta)^a := by
  subst a
  have ht := h.pos
  have ratio := h.ratio
  norm_num at ratio
  rw [Z, ← rpow_mul_natCast (by positivity),
    show theta*(↑(2:ℕ):ℝ) = 1+11/12 by norm_num [theta], rpow_add (by positivity), rpow_one]
  norm_num only [Nat.reduceSub, Nat.cast_one, one_mul]
  calc
    _ ≤ (1+t)*(1+3*t/4) := by nlinarith [square_le ht h.unit]
    _ ≤ _ := mul_le_mul_of_nonneg_left (chord ht.le h.unit) (by positivity)

theorem same : Z a (t^theta) ≤ ((1+t)^theta)^a := by
  rcases h.two.eq_or_lt with eq | gt
  · exact h.dense eq.symm
  · exact h.sparse gt

theorem mixed : Z a (1:ℝ) * (√(t^theta))^a ≤ ((1+t)^theta)^a := by
  have ht := h.pos
  have hu := rpow_nonneg ht.le theta
  rcases h.two.eq_or_lt with eq | gt
  · subst a
    rw [sq_sqrt hu]
    refine le_trans ?_ h.same
    norm_num [Z]
    nlinarith [sq_nonneg (1-t^theta)]
  · have ge : (3:ℝ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    have le : 2 * √(t^theta) ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow, sq_sqrt hu]
      have b := mul_le_mul_of_nonneg_right (show 4 ≤ (a:ℝ)^2 by nlinarith) hu
      nlinarith [h.large_small gt]
    calc
      _ ≤ (2 * √(t^theta))^a := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Z, one_add_one_eq_two, mul_one]
        exact sub_le_self _ (by positivity)
      _ ≤ 1 := pow_le_one₀ (by positivity) le
      _ ≤ _ := one_le_pow₀ (one_le_rpow (by linarith) (by norm_num [theta]))

end Window

theorem Z_nonneg (a : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Z a t := by
  have sub : ((a-1:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
  unfold Z
  linarith [one_add_mul_le_pow (show -2 ≤ t by linarith) a, mul_le_mul_of_nonneg_right sub ht]

end GraphCounting.Wilf.Insertion.Strip
