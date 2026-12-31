module

public import GraphCounting.Wilf.ColorPalette
public import GraphCounting.Wilf.InsertionGraphs

/-! # The unrestricted network of §10.3

The entrance to each row is the fixed graph count for that type.
After joining the types the exit from every column is zero. Both sides
use the very same row kernel at all tuples, even those of weight zero.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Finset Coloring Insertion LocalDivision LocalDivision.Unrestricted
open GraphCounting.Wilf.Membership (fixedGraphs)
open scoped Classical

variable {n D h : ℕ} [Fact h.Prime] {A B : Type} [CommRing A] [CommRing B]

private theorem by_cycles (p : ℕ → A) (σ : Equiv.Perm (Fin n)) :
    cycleProduct p (fullType σ) = ∏ c : Cycles σ, p (cycleLen c) := by
  simp only [cycleProduct, fullType, Multiset.map_map, Function.comp_def]
  rfl

theorem determinant_fixed (g : Grid h A) {z : A} (hz : z^(D+1) = 0)
    (wide : D + 2*n < h) (extract : A →+ B) (he : ∀ j ≤ 2*n.choose 2, extract (z^j) = 1)
    (s : Shape n) : extract ((graphFactors g n z).determinant s) = fixedGraphs s.val := by
  obtain ⟨σ, _, hs⟩ := Finset.mem_image.mp s.property
  let x : Cycles σ → A := fun _ => 1
  have out : cycleProduct (graphFactors g n z).outside s.val =
      _root_.Ring.inverse (outside (marks z x)) := by
    rw [← hs, by_cycles, outside, inverse_product]
    · simp [graphFactors, marks, x]
    · intro c
      apply IsNilpotent.isUnit_one_add
      obtain ⟨k, hk⟩ := marks_nilpotent (show IsNilpotent z from ⟨_,hz⟩) x c
      exact ⟨k, by rw [← pow_mul, mul_comm, pow_mul, hk, zero_pow (by decide)]⟩
  have rows : meanRows g.normal ((graphFactors g n z).rows s) = symbolMatrix (marks z x) := by
    ext i j
    rw [show marks z x = mark z x from rfl, symbol_mean g hz wide]
    simp only [meanRows, Matrix.of_apply, Factors.rows, ← hs, by_cycles, Grid.mean,
      mark, graphFactors, x, one_mul]
  rw [Factors.determinant, out, mul_comm, show (graphFactors g n z).normal = g.normal from rfl,
    rows, show x = _ from rfl, extract_fixed (show IsNilpotent z from ⟨_, hz⟩) extract he σ,
    card_fixed, pairOrbits_fullType, hs]
  rfl

/-- The coefficient ring modulo z^(D+1). -/
abbrev Truncated (B : Type) [CommRing B] (D : ℕ) :=
  AdjoinRoot ((Polynomial.X : Polynomial B)^(D+1))

namespace Truncated

def z (B : Type) [CommRing B] (D : ℕ) : Truncated B D := AdjoinRoot.root _

theorem z_nil : z B D ^ (D+1) = 0 := by
  unfold z
  rw [← AdjoinRoot.mk_X, ← map_pow]
  exact AdjoinRoot.mk_self

def coefficients (B : Type) [CommRing B] (D : ℕ) : Truncated B D →+ B :=
  (Polynomial.evalRingHom 1).toAddMonoidHom.comp
    (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (D+1))).toAddMonoidHom

theorem coefficients_z (j : ℕ) (hj : j ≤ D) : coefficients B D (z B D ^ j) = 1 := by
  nontriviality B
  open Polynomial in
    change eval 1 (AdjoinRoot.modByMonicHom (monic_X_pow (D+1)) (z B D ^ j)) = 1
  rw [z, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr]
  · simp
  · rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hj)

end Truncated


abbrev degreeCap (n : ℕ) := 2*n.choose 2
abbrev Base (n h : ℕ) := Ring n.factorial h
abbrev Series (n h : ℕ) := Truncated (Base n h) (degreeCap n)

def points (hn : n < h) : Grid h (Series n h) :=
  (factorialGrid hn).map (AdjoinRoot.of _)

theorem factorial_zero (n h : ℕ) : (n.factorial : Series n h) = 0 := by
  let f : ZMod n.factorial →+* Series n h :=
    (AdjoinRoot.of _).comp (AdjoinRoot.of _)
  rw [← map_natCast f, ZMod.natCast_self, map_zero]

def factorsAt (hn : n < h) : Factors n (ZMod h) (Series n h) :=
  graphFactors (points hn) n (Truncated.z _ _)

theorem palette (hn : n < h) : (factorsAt hn).HasColors :=
  graph_colors (points hn) Truncated.z_nil (Nat.factorial_pos n) (factorial_zero n h)

theorem entrance (hn : n < h) (wide : degreeCap n + 2*n < h) (s : Shape n) :
    Truncated.coefficients (Base n h) (degreeCap n) ((factorsAt hn).determinant s) =
      (fixedGraphs s.val : Base n h) :=
  determinant_fixed (points hn) Truncated.z_nil wide _ Truncated.coefficients_z s

/-- All the algebraic data for the local-division network are fixed here. -/
def network (pos : 0 < n) (wide : degreeCap n + 2*n < h) : Network :=
  let hn : n < h := by omega
  (factorsAt hn).network pos (factorial_zero n h) (palette hn)
    (project n.factorial h) (project_one _ _) (Truncated.coefficients _ _) (entrance hn wide)

theorem graph_positions (pos : 0 < n) (wide : degreeCap n + 2*n < h) :
    (u n : ℤ) = Fintype.card (network pos wide).Position +
      ∑ c : (network pos wide).Copy, (network pos wide).sign c :=
  (network pos wide).count_positions (total n)

end GraphCounting.Wilf.Fourier
