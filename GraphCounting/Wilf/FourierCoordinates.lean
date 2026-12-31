module

public import GraphCounting.Wilf.FourierNetwork

/-! # Arithmetic in the two monic quotients

Multiplication is convolution followed by reduction of each power of
the generator. The same coordinate formula works for the grid relation
and for truncation in the edge-end variable.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Polynomial Finset

namespace Coordinates

variable {A : Type} [CommRing A] {p : A[X]} (hm : p.Monic) {d : ℕ}

def entry (i : ℕ) : AdjoinRoot p →ₗ[A] A :=
  (lcoeff A i).comp (AdjoinRoot.modByMonicHom hm)

theorem reconstruct (hd : p.degree ≤ d) (a : AdjoinRoot p) :
    ∑ i ∈ range d, entry hm i a • AdjoinRoot.root p ^ i = a := by
  rw [← Fin.sum_univ_eq_sum_range]
  induction a using AdjoinRoot.induction_on with
  | _ f =>
    have eq := AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk p f)
    rw [AdjoinRoot.modByMonicHom_mk, ← sum_modByMonic_coeff hm hd, map_sum] at eq
    refine Eq.trans (sum_congr rfl fun i _ => ?_) eq
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
    rw [Algebra.smul_def]
    rfl

theorem ext (hd : p.degree ≤ d) {a b : AdjoinRoot p}
    (e : ∀ i < d, entry hm i a = entry hm i b) : a = b := by
  rw [← reconstruct hm hd a, ← reconstruct hm hd b]
  exact sum_congr rfl fun i hi => by rw [e i (mem_range.mp hi)]

theorem power {t : ℕ} (ht : (t : WithBot ℕ) < p.degree) (i : ℕ) :
    entry hm i (AdjoinRoot.root p ^ t) = if t = i then 1 else 0 := by
  nontriviality A
  have lt : (X^t : A[X]).degree < p.degree := by rwa [degree_X_pow]
  change (AdjoinRoot.modByMonicHom hm _).coeff _ = _
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr lt, coeff_X_pow]
  simp [eq_comm]

theorem nat (h : 0 < p.degree) (m i : ℕ) :
    entry hm i m = if i = 0 then m else 0 := by
  have one := power hm (t := 0) (by simpa using h) i
  rw [pow_zero] at one
  simpa [one, eq_comm, nsmul_eq_mul] using map_nsmul (entry hm i) m (1 : AdjoinRoot p)

theorem convolution (hd : p.degree ≤ d) (a b : AdjoinRoot p) (k : ℕ) :
    entry hm k (a*b) = ∑ i ∈ range d, ∑ j ∈ range d,
      entry hm i a * entry hm j b * entry hm k (AdjoinRoot.root p ^ (i+j)) := by
  conv_lhs => rw [← reconstruct hm hd a, ← reconstruct hm hd b]
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, pow_add, mul_assoc]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end Coordinates
end GraphCounting.Wilf.Fourier
