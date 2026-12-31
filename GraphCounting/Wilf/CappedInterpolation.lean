module

public import GraphCounting.Wilf.CappedPadding
public import GraphCounting.Wilf.LagrangeTime
public import GraphCounting.Wilf.Complexity
public import Mathlib.Data.Nat.Cast.Field
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FieldSimp

/-! # Integer interpolation of the capped rows

One factor R clears the denominators of every residual type at every
retained loss. We interpolate the scaled rows at integer nodes, leaving
the common factor R in place until the final division.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset Padding GraphCounting.Wilf.Membership

variable {m j k d J N : ℕ} {s : Multiset ℕ}

def scale (J : ℕ) := (4*J).factorial * 2^(8*J^2)

/-- After both denominators are cleared, each contribution is a natural number. -/
def scaledTerm (J m k d : ℕ) (s : Multiset ℕ) :=
  ((4*J).factorial / z s) * m^k * 2^(k*d) * 2^(8*J^2 - reference m k) * 2^(E s)

theorem scale_term (hm : 0 < m) (hd : d ≤ J) (hs : s ∈ residual m j k d) :
    (scale J : ℚ) * term m k d s = scaledTerm J m k d s := by
  obtain ⟨h, vol, pos, card, loss⟩ := mem_residual.mp hs
  have bounds := residual_bounds hm pos h card (by omega)
  rw [loss] at bounds
  have part : s ∈ partitions s.sum := mem_partitions.mpr ⟨rfl, pos⟩
  have dvd : z s ∣ (4*J).factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (by omega : s.sum ≤ 4*J))
    rw [← M_mul_z part]
    exact dvd_mul_left _ _
  have hz : (z s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.pos_of_dvd_of_pos dvd (Nat.factorial_pos _)).ne'
  have exponent : reference m k ≤ 8*J^2 := by
    have volume : m*k ≤ 4*J := by omega
    have degree : k ≤ 2*J := by omega
    nlinarith only [reference_upper m k, Nat.mul_le_mul volume degree, Nat.zero_le (J^2)]
  have split : (2 : ℚ)^(8*J^2) = 2^(8*J^2 - reference m k) * 2^(reference m k) := by
    rw [← pow_add, Nat.sub_add_cancel exponent]
  simp only [scale, term, weight, scaledTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_div dvd hz, split]
  field_simp

noncomputable def coefficient (J m j d k : ℕ) : ℕ :=
  ∑ s ∈ residual m j k d, scaledTerm J m k d s

/-- The integer values to be read as digits in equation (2.7). -/
noncomputable def scaledRow (J m j d c : ℕ) : ℕ :=
  ∑ k ∈ range (2*d+1), c.descFactorial k * coefficient J m j d k

theorem scale_row (hm : 0 < m) (hd : d ≤ J) (j c : ℕ) :
    (scale J : ℚ) * row m j d c = scaledRow J m j d c := by
  rw [row, mul_sum, scaledRow, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_sum, Nat.cast_mul, coefficient, Nat.cast_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun _ hs => scale_term hm hd hs)

/-- Reconstruct a row at any target c. Reading the first 2d+1 samples of
the common interval suffices at loss d. -/
def interpolate (N d c : ℕ) (samples : ℕ → ℤ) : ℕ :=
  LagrangeRows.read N (2*d) c samples

theorem interpolate_eq (_hN : 2*d ≤ N) (c : ℕ) {samples : ℕ → ℤ}
    (hs : ∀ i, i ≤ 2*d → samples i = (scaledRow J m j d (N+i) : ℤ)) :
    interpolate N d c samples = scaledRow J m j d c := by
  exact LagrangeRows.read_falling c (coefficient J m j d) hs

open Turing.MultiTapeTM ComputableInPolyTime

/-- The interpolation uses unary orders and binary samples and output. -/
theorem interpolate_poly {X : Type} {src : X ↪ List Bool} {start loss target : X → ℕ}
    {samples : X → ℕ → ℤ} (hN : ComputableInPolyTime start src encUnary)
    (hd : ComputableInPolyTime loss src encUnary) (hc : ComputableInPolyTime target src encUnary)
    (hs : ComputableInPolyTime (fun p : X × ℕ => samples p.1 p.2) (encProd src encUnary) encIntBin) :
    ComputableInPolyTime (fun x => interpolate (start x) (loss x) (target x) (samples x))
      src encNat := by
  exact LagrangeRows.read_poly hN (unary_mul' (const 2) hd) hc hs

end GraphCounting.Wilf.Capped
