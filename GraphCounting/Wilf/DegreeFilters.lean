module

public import GraphCounting.Wilf.ColorPalette

/-! # Individual degree tests and power sums

The finite grid selects the coefficient of each allowed degree. The
proof also allows an extra marker q, which will be the cost variable in
§11.3. Once the table of coefficients has been formed, this step involves
no enumeration of the colors.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf

open Finset
variable {A : Type} [CommRing A] {D h : ℕ} [Fact h.Prime]

namespace Fourier.Grid

variable (g : Grid h A)

/-- On a point indexed by j the inverse s-th power has index −js. -/
def test (S : Finset ℕ) (j : ZMod h) := ∑ s ∈ S, g.point (j * -(s : ZMod h))

theorem degree_test {S : Finset ℕ} (hs : ∀ s ∈ S, s < h) {d : ℕ} (hd : d < h) :
    g.mean (fun j => g.test S j * g.point j ^ d) = if d ∈ S then 1 else 0 := by
  simp only [test, sum_mul, g.power]
  rw [mean_sum]
  have term (s : ℕ) (hsh : s ∈ S) :
      g.mean (fun j => g.point (j * -(s : ZMod h)) * g.point (j*d)) =
        if d = s then 1 else 0 := by
    have small : ((d : ℤ)-s).natAbs < h := by have := hs s hsh; omega
    simpa using g.isolate small 1
  rw [sum_congr rfl term]
  simp

/-- One summand for the split in (11.2). -/
def gate (S : Finset ℕ) (j : ZMod h) (d : ℕ) :=
  g.normal * g.test S j * g.point j ^ d

theorem sum_gate {S : Finset ℕ} (hs : ∀ s ∈ S, s < h) {d : ℕ} (hd : d < h) :
    ∑ j, g.gate S j d = if d ∈ S then 1 else 0 := by
  simpa only [gate, mean, mul_sum, mul_assoc] using g.degree_test hs hd

end Fourier.Grid

namespace Coloring

variable (g : Fourier.Grid h A) {z : A}

/-- The colors themselves are a mathematical indexing set. This equality
allows the evaluation to use only the series instead. -/
theorem filter_palette {κ : Type} [Fintype κ] (d : κ → ℕ) (w : κ → A)
    (hz : z^(D+1) = 0) (wide : D < h) {S : Finset ℕ} (hs : ∀ s ∈ S, s < h)
    {r : ℕ} (hr : 0 < r) {F : A → A}
    (expansion : ∀ x, F x = ∑ a, x^(d a) * (z^(d a)*w a)^r) (q : A) :
    g.mean (fun j => g.test S j * F (g.point j * q)) =
      ∑ a with d a ∈ S, q^(d a) * (z^(d a)*w a)^r := by
  simp_rw [expansion, mul_sum, mul_pow (g.point _) q]
  rw [Fourier.Grid.mean_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases le : d a ≤ D
  · have eq := g.mean_mul (fun j => g.test S j * g.point j ^ d a)
      (q^d a * (z^d a*w a)^r)
    rw [g.degree_test hs (le.trans_lt wide)] at eq
    simpa only [mul_assoc, ite_mul, one_mul, zero_mul] using eq
  · have zero : z ^ (d a) = 0 := pow_eq_zero_of_le (by omega) hz
    simp [zero, zero_pow hr.ne', Fourier.Grid.mean]

/-- The same palette filtered by S works for all positive lengths. -/
theorem Palette.restrict {F : ℕ → A → A} (hf : Palette z F)
    (hz : z^(D+1) = 0) (wide : D < h) {S : Finset ℕ} (hs : ∀ s ∈ S, s < h) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → A), ∀ r, 0 < r →
      g.mean (fun j => g.test S j * F r (g.point j)) = ∑ a, w a ^ r := by
  classical
  obtain ⟨κ, _, d, w, hF⟩ := hf
  refine ⟨{a // d a ∈ S}, inferInstance, fun a => z^d a.val*w a.val, fun r hr => ?_⟩
  have eq := filter_palette g d w hz wide hs hr (hF r hr) 1
  simp only [mul_one, one_pow, one_mul] at eq
  exact eq.trans (Finset.sum_subtype _ (by simp) _)

end Coloring
end GraphCounting.Wilf
