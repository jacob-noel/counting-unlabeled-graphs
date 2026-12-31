module

public import GraphCounting.Wilf.FourierMatrix
public import GraphCounting.Wilf.LocalDivisionGraph

/-! # From integer coefficients to colors, §10.1

A palette is a finite expansion valid simultaneously at all positive
cycle lengths. Keep the degree separate from the other part of a weight.
Then a term above the truncation degree vanishes before any grid test.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Coloring

open Finset
variable {A : Type} [CommRing A] {z : A} {F G : ℕ → A → A}

/-- A color a has degree d(a) and weight z^d(a) w(a). -/
def Palette (z : A) (F : ℕ → A → A) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℕ) (w : κ → A),
    ∀ r, 0 < r → ∀ x, F r x = ∑ a, x^(d a) * (z^(d a) * w a)^r

namespace Palette

theorem term (z : A) (s : ℕ) (a : A) :
    Palette z (fun r x => x^s * (z^s * a)^r) :=
  ⟨Unit, inferInstance, fun _ => s, fun _ => a, by simp⟩

theorem one (z : A) : Palette z (fun _ _ => 1) := by
  simpa using term z 0 1

theorem zero (z : A) : Palette z (fun _ _ => 0) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩

theorem add (hf : Palette z F) (hg : Palette z G) :
    Palette z (fun r x => F r x + G r x) := by
  obtain ⟨κ, _, d, w, f⟩ := hf
  obtain ⟨ι, _, e, v, g⟩ := hg
  refine ⟨κ ⊕ ι, inferInstance, Sum.elim d e, Sum.elim w v, fun r hr x => ?_⟩
  dsimp only
  rw [f r hr, g r hr, Fintype.sum_sum_type]
  rfl

theorem mul (hf : Palette z F) (hg : Palette z G) :
    Palette z (fun r x => F r x * G r x) := by
  obtain ⟨κ, _, d, w, f⟩ := hf
  obtain ⟨ι, _, e, v, g⟩ := hg
  refine ⟨κ × ι, inferInstance, fun p => d p.1 + e p.2, fun p => w p.1 * v p.2,
    fun r hr x => ?_⟩
  dsimp only
  rw [f r hr, g r hr, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [pow_add, mul_pow]; ac_rfl

/-- Multiplicity is taken once per cycle. In particular, L−1 copies
implement a negative coefficient also at even lengths. -/
theorem neg {L : ℕ} (hf : Palette z F) (pos : 0 < L) (char : (L : A) = 0) :
    Palette z (fun r x => -F r x) := by
  obtain ⟨κ, _, d, w, f⟩ := hf
  refine ⟨Fin (L-1) × κ, inferInstance, d ∘ Prod.snd, w ∘ Prod.snd, fun r hr x => ?_⟩
  dsimp only
  rw [f r hr, Fintype.sum_prod_type]
  simp only [Function.comp_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub pos, char, Nat.cast_one, zero_sub, neg_one_mul]

theorem pow (hf : Palette z F) (m : ℕ) : Palette z (fun r x => F r x ^ m) := by
  induction m with
  | zero => simpa using one z
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hf

theorem prod {ι : Type} (s : Finset ι) {f : ι → ℕ → A → A}
    (hf : ∀ i, Palette z (f i)) : Palette z (fun r x => ∏ i ∈ s, f i r x) := by
  induction s using Finset.cons_induction with
  | empty => simp only [prod_empty]; exact one z
  | cons a s ha ih => simp only [prod_cons]; exact (hf a).mul ih

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → A → A}
    (hf : ∀ i, Palette z (f i)) : Palette z (fun r x => ∑ i ∈ s, f i r x) := by
  induction s using Finset.cons_induction with
  | empty => simp only [sum_empty]; exact zero z
  | cons a s ha ih => simp only [sum_cons]; exact (hf a).add ih

theorem inverse {D : ℕ} (hf : Palette z F)
    (nil : ∀ r, 0 < r → ∀ x, F r x ^ (D+1) = 0) :
    Palette z (fun r x => Ring.inverse (1 - F r x)) := by
  have ge := sum (range (D+1)) (f := fun i r x => F r x ^ i) (fun i => hf.pow i)
  obtain ⟨κ, inst, d, w, h⟩ := ge
  exact ⟨κ, inst, d, w, fun r hr x => (Fourier.inverse_sum (nil r hr x)).trans (h r hr x)⟩

end Palette


open LocalDivision.Unrestricted

variable {h n D L : ℕ} [Fact h.Prime] (g : Fourier.Grid h A)

/-- The single-cycle series in (10.1), including its degree marker. -/
def series (z : A) (y : Tuple n (ZMod h)) (r : ℕ) (x : A) : A :=
  Ring.inverse (1+(x*z^r)^2) * ∏ i, Fourier.rowFactor g r (x*z^r) (y i)

private theorem factor_term (z a : A) (s : ℕ) :
    Palette z (fun r x => (x*z^r)^s * a^r) := by
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm s, mul_assoc] using Palette.term z s a

private theorem factor_nil (hz : z^(D+1) = 0) (a : A) (s : ℕ) (hs : 0 < s) :
    ∀ r, 0 < r → ∀ x : A, ((x*z^r)^s * a^r)^(D+1) = 0 := by
  intro r hr x
  rw [mul_pow, ← pow_mul, Nat.mul_comm s, pow_mul, mul_pow, ← pow_mul,
    Nat.mul_comm r, pow_mul, hz, zero_pow hr.ne', mul_zero, zero_pow hs.ne', zero_mul]

theorem series_palette (hz : z^(D+1) = 0) (pos : 0 < L) (char : (L : A) = 0)
    (y : Tuple n (ZMod h)) : Palette z (series g z y) := by
  have square : Palette z (fun r x => (x*z^r)^2) := by simpa using factor_term z 1 2
  have outside : Palette z (fun r x => Ring.inverse (1+(x*z^r)^2)) := by
    have nil : ∀ r, 0 < r → ∀ x : A, (-((x*z^r)^2))^(D+1) = 0 := by
      intro r hr x
      rw [neg_pow]
      have e := factor_nil hz 1 2 (by decide) r hr x
      simpa using e
    simpa using (square.neg pos char).inverse nil
  apply outside.mul
  apply Palette.prod
  intro i
  have numerator := (Palette.one z).add ((factor_term z (g.point (y i)) 2).neg pos char)
  have denom (a : A) := (factor_term z a 1).inverse (factor_nil hz a 1 (by decide))
  simpa only [Fourier.rowFactor, pow_one, sub_eq_add_neg] using
    ((numerator.mul (denom (g.point (y i)))).mul (denom (g.point (-y i))))

/-- The factors used on the unrestricted graph network. -/
def graphFactors (n : ℕ) (z : A) : Factors n (ZMod h) A where
  normal := g.normal
  kernel := Fourier.kernel g
  outside r := Ring.inverse (1+(z^r)^2)
  symbol r := Fourier.rowFactor g r (z^r)

theorem graph_colors (hz : z^(D+1) = 0) (pos : 0 < L) (char : (L : A) = 0) :
    (graphFactors g n z).HasColors := by
  intro y
  obtain ⟨κ, inst, d, w, hs⟩ := series_palette g hz pos char y
  refine ⟨κ, inst, fun a => z^(d a)*w a, fun r hr _ => ?_⟩
  simpa only [series, one_mul, one_pow, Factors.cycle, graphFactors] using hs r hr 1

end GraphCounting.Wilf.Coloring
