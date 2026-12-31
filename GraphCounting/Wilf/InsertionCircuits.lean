module

public import GraphCounting.Wilf.Insertion
import Mathlib.Tactic.Ring

/-! # Determinants on the circuits of a weighted shift

Reading the cross factor in (9.1). A step of size s on the r positions
makes gcd(r,s) circuits. On each one the determinant can use either
all diagonal entries or the entire circuit.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix
variable {R : Type*} [CommRing R] {m r s : ℕ}

/-- Identity minus a weighted circuit, in circuit order. -/
def circuit (w : Fin m → R) : Matrix (Fin m) (Fin m) R :=
  .of fun i j => (if i = j then 1 else 0) -
    if j.val = (i.val+1)%m then w i else 0

private theorem step_mod (i : Fin (m+1)) :
    (i.val+1)%(m+1) = if i = Fin.last m then 0 else i.val+1 := by
  split
  · next h => simp [h]
  · next h =>
    simp [Fin.ext_iff] at h
    exact Nat.mod_eq_of_lt (by omega)

private theorem det_diagonal_minor (w : Fin (m+1) → R) :
    ((circuit w).submatrix Fin.succ Fin.succ).det = 1 := by
  have tri : ((circuit w).submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [circuit, step_mod, Fin.ext_iff]
    split_ifs <;> first | contradiction | omega | simp
  rw [Matrix.det_of_isUpperTriangular tri]
  apply Finset.prod_eq_one
  intro i _
  simp [circuit, step_mod, Fin.ext_iff]
  split <;> intro h <;> omega

private theorem det_wrap_minor (w : Fin (m+1) → R) :
    ((circuit w).submatrix Fin.castSucc Fin.succ).det =
      (-1)^m * ∏ i : Fin m, w i.castSucc := by
  have tri : ((circuit w).submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [circuit, step_mod, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  rw [Matrix.det_of_isLowerTriangular _ tri]
  have d (i : Fin m) :
      circuit w i.castSucc i.succ = -1 * w i.castSucc := by
    simp [circuit, step_mod, Fin.ext_iff, i.isLt.ne]
  simp only [submatrix_apply, d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem det_circuit (hm : 0 < m) (w : Fin m → R) :
    (circuit w).det = 1 - ∏ i, w i := by
  cases m with
  | zero => contradiction
  | succ m =>
    by_cases h : m = 0
    · subst m
      simp [circuit]
    have ne : (0 : Fin (m+1)) ≠ Fin.last m := by simp [Fin.ext_iff, Ne.symm h]
    rw [Matrix.det_succ_column_zero, ← Finset.sum_subset
      (Finset.subset_univ ({0, Fin.last m} : Finset (Fin (m+1)))), Finset.sum_pair ne]
    · rw [Fin.succAbove_zero, Fin.succAbove_last, det_diagonal_minor, det_wrap_minor]
      simp only [circuit, of_apply, step_mod, ne, ne.symm, ite_true, ite_false, Fin.val_zero,
        Fin.val_last, pow_zero, zero_sub, sub_zero, mul_one, Nat.zero_add,
        Nat.zero_ne_one]
      rw [Fin.prod_univ_castSucc w]
      have hsign : (-1:R)^m * (-1)^m = 1 := pow_mul_pow_eq_one m (by simp)
      rw [show (-1:R)^m * -w (Fin.last m) * ((-1)^m * ∏ i : Fin m, w i.castSucc) =
        ((-1)^m * (-1)^m) * -( (∏ i : Fin m, w i.castSucc) * w (Fin.last m)) by ring, hsign]
      simp [sub_eq_add_neg]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp [circuit, step_mod, show i ≠ 0 by tauto, show i ≠ Fin.last m by tauto]


/-- Each full turn of the shift contributes its multiplier once. -/
theorem shift_pow (hr : 0 < r) (s : ℕ) (x : R) (i j : Fin r) :
    (shift r x ^ s) i j = if j.val = (i.val+s)%r then x^((i.val+s)/r) else 0 := by
  induction s generalizing i with
  | zero =>
    simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt, Matrix.one_apply,
      Fin.ext_iff, eq_comm]
  | succ s ih =>
    rw [pow_succ', shift_mul]
    split
    · next h => rw [ih]; simp only [show i.val+(s+1) = i.val+1+s by omega]
    · next h =>
      rw [ih, show i.val+(s+1) = r+s by omega, Nat.add_div_left _ hr]
      simp [pow_succ', mul_ite]

/-- Circuit a consists of a, a+s, a+2s, ... modulo r. -/
def stepIndex (hr : 0 < r) (s : ℕ) :
    Fin (r / r.gcd s) × Fin (r.gcd s) ≃ Fin r := by
  let f : Fin (r / r.gcd s) × Fin (r.gcd s) → Fin r :=
    fun p => ⟨(p.2.val+s*p.1.val)%r, Nat.mod_lt _ hr⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro ⟨i, a⟩ ⟨j, b⟩ e
    have he : a.val + s*i.val ≡ b.val + s*j.val [MOD r] := congrArg Fin.val e
    have hg := he.of_dvd (Nat.gcd_dvd_left r s)
    have hs (k : ℕ) : (r.gcd s) ∣ s*k := dvd_mul_of_dvd_left (Nat.gcd_dvd_right r s) k
    have ha : a = b := by
      apply Fin.ext
      simpa [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hs i.val),
        Nat.mod_eq_zero_of_dvd (hs j.val), Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
        using hg
    subst b
    have hi := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he).cancel_left_div_gcd hr
    rw [Fin.ext (hi.eq_of_lt_of_lt i.isLt j.isLt)]
  · simp [Nat.div_mul_cancel (Nat.gcd_dvd_left r s)]

theorem stepIndex_val (hr : 0 < r) (s : ℕ) (i : Fin (r / r.gcd s)) (a : Fin (r.gcd s)) :
    (stepIndex hr s (i, a)).val = (a.val + s*i.val)%r := rfl

private theorem full_turn (r s : ℕ) : s*(r/r.gcd s) = r*(s/r.gcd s) := by
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left r s),
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right r s), mul_comm s]

theorem stepIndex_next (hr : 0 < r) (s : ℕ) (k : Fin (r / r.gcd s)) (a : Fin (r.gcd s)) :
    (stepIndex hr s (⟨(k.val+1)%(r/r.gcd s),
      Nat.mod_lt _ ((Nat.zero_le _).trans_lt k.isLt)⟩, a)).val = ((stepIndex hr s (k, a)).val + s)%r := by
  simp only [stepIndex_val]
  rw [Nat.mod_add_mod,
    show a.val+s*k.val+s = a.val+s*(k.val+1) by ring]
  by_cases h : k.val+1 < r/r.gcd s
  · rw [Nat.mod_eq_of_lt h]
  · rw [show k.val+1 = r/r.gcd s by omega, Nat.mod_self, mul_zero, add_zero, full_turn,
      Nat.add_mul_mod_self_left]


/-- The number of turns after k steps is the quotient of the traveled
distance (including the starting offset) by r. -/
private theorem turns (hr : 0 < r) (s : ℕ) (a : Fin (r.gcd s)) (k : ℕ) :
    ∑ i ∈ Finset.range k, (((a.val+s*i)%r+s)/r) = (a.val+s*k)/r := by
  have ha := a.isLt.trans_le (Nat.gcd_le_left s hr)
  induction k with
  | zero => simp [Nat.div_eq_of_lt ha]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.mod_add_div (a.val+s*k) r
    have g := Nat.mod_add_div ((a.val+s*k)%r+s) r
    apply Eq.symm
    refine ((Nat.div_mod_unique (a := a.val+s*(k+1)) (c := ((a.val+s*k)%r+s)%r) hr).mpr
      ⟨?_, Nat.mod_lt _ hr⟩).1
    rw [Nat.mul_add, Nat.mul_succ]
    omega

theorem circuit_turns (hr : 0 < r) (s : ℕ) (a : Fin (r.gcd s)) :
    ∑ i : Fin (r/r.gcd s), ((stepIndex hr s (i,a)).val+s)/r = s/r.gcd s := by
  simp only [stepIndex_val]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((a.val+s*i)%r+s)/r), turns hr s a, full_turn]
  have ha := a.isLt.trans_le (Nat.gcd_le_left s hr)
  rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt ha, zero_add]

/-- Each circuit has one weighted edge to its next position. -/
def circuitWeight (hr : 0 < r) (s : ℕ) (x y : R) (a : Fin (r.gcd s))
    (i : Fin (r/r.gcd s)) : R := y * x^(((stepIndex hr s (i,a)).val+s)/r)

theorem circuits (hr : 0 < r) (s : ℕ) (x y : R) :
    (1 - y • shift r x ^ s).submatrix (stepIndex hr s) (stepIndex hr s) =
      Matrix.blockDiagonal (fun a => circuit (circuitWeight hr s x y a)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have iff :
      (stepIndex hr s (j,b)).val = ((stepIndex hr s (i,a)).val+s)%r ↔
        j.val = (i.val+1)%(r/r.gcd s) ∧ a = b := by
    rw [← stepIndex_next hr s i a, ← Fin.ext_iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    simp [Fin.ext_iff, eq_comm]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, shift_pow hr, iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
    Matrix.blockDiagonal_apply, circuit, of_apply, circuitWeight]
  by_cases h : a = b <;> simp [h, mul_ite]

/-- The cross-orbit determinant for two cycle lengths. -/
theorem det_cross (hr : 0 < r) (s : ℕ) (x y : R) :
    (1 - y • shift r x ^ s).det = (1 - y^(r/r.gcd s)*x^(s/r.gcd s))^(r.gcd s) := by
  have hm := Nat.div_pos (Nat.gcd_le_left s hr) (Nat.gcd_pos_of_pos_left s hr)
  rw [← Matrix.det_submatrix_equiv_self (stepIndex hr s), circuits, det_blockDiagonal]
  have same (a) : (circuit (circuitWeight hr s x y a)).det =
      1 - y^(r/r.gcd s)*x^(s/r.gcd s) := by
    rw [det_circuit hm]
    simp only [circuitWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, circuit_turns hr s a]
  simp [same]

end GraphCounting.Wilf.Insertion
