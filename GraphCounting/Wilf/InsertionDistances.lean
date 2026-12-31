module

public import GraphCounting.Wilf.Insertion
import Mathlib.Tactic.Ring

/-! # Distances within the inserted cycle

Pair the two ends of a reversed list and continue with the shorter list.
Each pair of distances contributes 1−x², while an unpaired central
distance contributes 1−x for the antipodal matching.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

open Matrix
variable {R : Type*} [CommRing R] {m : ℕ}

private def distances (m : ℕ) (x : R) : Matrix (Fin m) (Fin m) R :=
  .of fun i j => (if i = j then 1 else 0) - if i.val+j.val+1 = m then x else 0

private def pairEnds (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m+2) :=
  let f : Fin 2 ⊕ Fin m → Fin (m+2) := Sum.elim
    (fun i => if i = 0 then 0 else Fin.last (m+1))
    (fun i => i.succ.castSucc)
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr <| by
    constructor
    · rintro (i|i) (j|j)
      all_goals simp [f]
      all_goals
        split_ifs <;> simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero,
          Fin.val_castSucc, Fin.val_succ] at * <;> omega
    · simp [Nat.add_comm]

private theorem split_distances (m : ℕ) (x : R) :
    (distances (m+2) x).submatrix (pairEnds m) (pairEnds m) =
      fromBlocks (distances 2 x) 0 0 (distances m x) := by
  ext (i|i) (j|j)
  all_goals simp [distances, pairEnds]
  all_goals
    split_ifs <;>
      (try simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, Fin.val_castSucc,
        Fin.val_succ] at *) <;>
      first | contradiction | omega | simp

private theorem pair_step (m : ℕ) (x : R) :
    (distances (m+2) x).det = (1-x^2)*(distances m x).det := by
  rw [← Matrix.det_submatrix_equiv_self (pairEnds m), split_distances,
    det_fromBlocks_zero₂₁, Matrix.det_fin_two]
  simp [distances]
  ring

private theorem det_distances (m : ℕ) (x : R) :
    (distances m x).det = (1-x^2)^(m/2) * (1-x)^(m%2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [distances]
  | more m ih _ =>
    rw [pair_step, ih, Nat.add_div_right _ (by decide : 0 < 2),
      Nat.add_mod_right, pow_succ]
    ring

/-- The distance-zero pair contributes one extra factor of 1−x². -/
theorem det_reversal {r : ℕ} (hr : 0 < r) (x : R) :
    (1-x • reversal (R := R) r).det =
      (1-x^2) * ((1-x^2)^((r-1)/2) * (1-x)^((r+1)%2)) := by
  have same : 1-x • reversal (R := R) r = distances (r+1) x := by
    ext i j
    have h : i.rev = j ↔ i.val+j.val+1 = r+1 := by
      rw [Fin.ext_iff, Fin.val_rev]
      omega
    simp [Matrix.one_apply, reversal, distances, h, mul_ite]
  rw [same, det_distances, show (r+1)/2 = (r-1)/2+1 by omega, pow_succ']
  exact mul_assoc _ _ _

end GraphCounting.Wilf.Insertion
