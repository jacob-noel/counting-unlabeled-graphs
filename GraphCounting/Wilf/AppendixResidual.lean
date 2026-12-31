module

public import GraphCounting.Wilf.AppendixTables
import Mathlib.Tactic.Ring

/-! # Residual loss for the cross-orbit table

For the exact cycle counts, every residual slot is occupied and
every part is at least two. The two cases of Lemma 2.2 apply to these
types with the same reference after the cross-orbit offset.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership

variable {m k : ℕ} {s : Multiset ℕ}

/-- Multiplying a Z reply by 2^{c floor(m/2)} lets both tables use
the same denominator. For Z these extra binary places cancel exactly
the c floor(m/2) term of the old reference. -/
def Mode.offset : Mode → ℕ → ℕ → ℕ
  | .all, _, _ => 0
  | .cross, m, c => c*(m/2)

def Mode.score (w : Mode) (m : ℕ) (s : Multiset ℕ) :=
  w.exponent s + w.offset m s.card

theorem score_pad (w : Mode) (m t : ℕ) (s : Multiset ℕ) :
    w.score m (pad m t s) = w.score m s + reference m t + t * gcdSum m s := by
  cases w with
  | all => simpa [Mode.score, Mode.exponent, Mode.offset] using E_pad m t s
  | cross =>
    simp only [Mode.score, Mode.exponent, Mode.offset, G_pad, card_pad, reference]
    ring

/-- Equation (2.6) in the common normalization for D and Z. -/
theorem score_loss (w : Mode) (hm : 0 < m) {j d : ℕ} (hs : s ∈ residual m j k d) (t : ℕ) :
    4 * w.score m (pad m t s) + 4 * t * d + k^2 ≤ 4 * reference m (t+k) + 2*k := by
  obtain ⟨h, count, _⟩ := mem_filter.mp hs
  obtain ⟨none, vol, pos, le, rfl⟩ := Capped.mem_residual.mp h
  cases w with
  | all => simpa [Mode.score, Mode.exponent, Mode.offset] using
      Padding.residual_loss hm pos none le (by omega) t
  | cross =>
    have loss := Padding.residual_cross_loss hm pos none le (by omega) t
    simp only [Mode.score, Mode.exponent, Mode.offset, card_pad, count, reference]
    omega

/-- The digit estimate uses the residual coefficient before restoring
the copies of m. -/
theorem score_bound (w : Mode) (hm : 0 < m) {j d : ℕ} (hs : s ∈ residual m j k d) :
    4 * w.score m s + k^2 ≤ 4 * reference m k + 2*k := by
  simpa using score_loss w hm hs 0

end GraphCounting.Wilf.Appendix
