module

public import GraphCounting.Wilf.CoefficientTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The two reduction rules for powers

The relation for the grid identifies the last power with the negative
sum of the earlier ones. Truncation in z simply discards high powers.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier

open Polynomial Finset Coordinates
open Turing.MultiTapeTM ComputableInPolyTime LocalDivision

variable {L h : ℕ} [Fact h.Prime]

theorem modulus_degree (L h : ℕ) [Fact h.Prime] [Nontrivial (ZMod L)] :
    (modulus L h).degree = ↑(h-1) := by
  have pos := (Fact.out : h.Prime).pos
  apply le_antisymm
  · apply (degree_sum_le _ _).trans
    apply Finset.sup_le
    intro i hi
    rw [degree_X_pow]
    exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (mem_range.mp hi))
  · apply le_degree_of_ne_zero
    simp [modulus, coeff_X_pow, Nat.sub_lt pos (by decide : 0 < 1)]

theorem reduce_grid [Nontrivial (ZMod L)] (t i : ℕ) (hi : i < h-1) :
    entry (show (modulus L h).Monic from monic_geom_sum_X (Fact.out : h.Prime).ne_zero)
      i (root L h ^ t) =
      if t%h = h-1 then -1 else if t%h = i then 1 else 0 := by
  have pos := (Fact.out : h.Prime).pos
  have hm : (modulus L h).Monic := monic_geom_sum_X pos.ne'
  have small (k : ℕ) (hk : k < h-1) :
      entry hm i (root L h ^ k) = if k = i then 1 else 0 :=
    power hm (by rw [modulus_degree]; exact Nat.cast_lt.mpr hk) i
  rw [← periodic L h t]
  split
  next eq =>
    have e : (∑ j ∈ Finset.range (h-1), root L h ^ j) + root L h ^ (h-1) = 0 := by
      rw [← sum_range_succ, Nat.sub_add_cancel pos, root_sum]
    have rel := congrArg (entry hm i) e
    rw [map_add, map_zero, map_sum, sum_congr rfl (fun j hj => small j (mem_range.mp hj))] at rel
    rw [eq]
    simpa [hi] using eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans rel)
  next ne =>
    have := Nat.mod_lt t pos
    exact small _ (by omega)

variable {I K : Type} {src : I ↪ List Bool} {dst : K ↪ List Bool}
  {A : I → Type} [∀ x, CommRing (A x)]

def truncation (C : Codec src A dst) [∀ x, Nontrivial (A x)] {D : I → ℕ}
    (time : ComputableInPolyTime D src encUnary) :
    C.Relation (fun x => X^(D x+1)) (fun x => D x+1) where
  monic _ := monic_X_pow _
  degree _ := degree_X_pow _
  pos _ := Nat.succ_pos _
  size := unary_add' time (const 1)
  reduce x t i := C.nat x (if t = i then 1 else 0)
  correct x t i hi := by
    rw [C.nat_eq]
    by_cases ht : t < D x+1
    · rw [power _ (by rw [degree_X_pow]; exact Nat.cast_lt.mpr ht)]
      split <;> simp
    · have zero := pow_eq_zero_of_le (Nat.le_of_not_gt ht) (Truncated.z_nil (B := A x))
      rw [ite_eq_right (show t ≠ i by omega), Nat.cast_zero]
      change _ = C.encode x (entry _ i (Truncated.z _ _ ^ t))
      rw [zero, map_zero (entry _ i)]
  time := C.nat_poly (fst' (fst _ _)) (ite_decide
    (unary_beq (snd' (fst _ _)) (snd _ _)) (const 1) (const 0))


variable {m H : I → ℕ} [∀ x, NeZero (m x)] [∀ x, Nontrivial (ZMod (m x))]
  [∀ x, Fact (H x).Prime]

def cyclotomic (tm : ComputableInPolyTime m src encNat)
    (th : ComputableInPolyTime H src encUnary) :
    (Codec.residues tm).Relation (fun x => modulus (m x) (H x)) (fun x => H x-1) where
  monic x := monic_geom_sum_X (Fact.out : (H x).Prime).ne_zero
  degree x := modulus_degree _ _
  pos x := Nat.sub_pos_of_lt (Fact.out : (H x).Prime).one_lt
  size := unary_sub' th (const 1)
  reduce x t i := if t % H x = H x-1 then m x-1 else if t % H x = i then 1 else 0
  correct x t i hi := by
    change _ = ZMod.val (entry _ _ (root _ _ ^ _))
    rw [reduce_grid _ _ hi]
    have e := ZMod.val_one'' (n := m x) (ZMod.nontrivial_iff.mp inferInstance)
    split
    · rw [ZMod.val_neg_of_ne_zero, e]
    · split
      · exact e.symm
      · exact ZMod.val_zero.symm
  time := by
    have x := fst' (fst (encProd src encUnary) encUnary)
    have t := snd' (fst (encProd src encUnary) encUnary)
    have i := snd (encProd src encUnary) encUnary
    have j := unary_mod' t (th.comp x)
    exact ite_decide (unary_beq j (unary_sub' (th.comp x) (const 1)))
      (binary_sub' (tm.comp x) (const 1)) (ite_decide (unary_beq j i) (const 1) (const 0))

theorem ring_nontrivial (L h : ℕ) [Fact h.Prime] [Nontrivial (ZMod L)] :
    Nontrivial (Ring L h) := by
  refine ⟨0, 1, fun e => zero_ne_one (α := ZMod L) ?_⟩
  exact (map_zero (project L h)).symm.trans ((congrArg (project L h) e).trans (project_one L h))

end GraphCounting.Wilf.Fourier
