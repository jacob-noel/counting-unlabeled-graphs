module

public import GraphCounting.Wilf.InsertionUpperIncidence

/-! # The rising factorial enumerates permutations by cycles

Label the new element zero and increase all previous labels by one.
Its image chooses either a separate cycle or the point before which
it is inserted. In the second case deleting zero preserves every cycle.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Upper

open Finset Equiv

variable {n : ℕ}

/-- Descend a function constant along the steps of the permutation. -/
private def descend {X : Type} (σ : Perm (Fin n)) (f : Fin n → X)
    (step : ∀ i, f (σ i) = f i) : Cycles σ → X :=
  Quotient.lift f fun i j h => by
    have along (k : ℕ) : f ((σ^k) i) = f i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, step, ih]
    obtain ⟨k, _, rfl⟩ := (show σ.SameCycle i j from h).exists_pow_eq'
    exact (along k).symm

private abbrev place (p : Fin (n+1)) (σ : Perm (Fin n)) :=
  Perm.decomposeFin.symm (p,σ)

private def retain (p : Fin (n+1)) (σ : Perm (Fin n)) :
    Cycles σ → Cycles (place p σ) :=
  descend σ (fun i => classOf (place p σ) i.succ) (by
    intro i
    have step := classOf_apply (place p σ) i.succ
    rw [show place p σ i.succ = swap 0 p (σ i).succ from
      Perm.decomposeFin_symm_apply_succ σ p i] at step
    by_cases eq : (σ i).succ = p
    · rw [eq,swap_apply_right] at step
      have h := classOf_apply (place p σ) 0
      rw [show place p σ 0 = p from Perm.decomposeFin_symm_apply_zero p σ] at h
      exact (congrArg _ eq).trans (h.trans step)
    · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) eq] at step
      exact step)

private def ownCycle (σ : Perm (Fin n)) : Cycles (place 0 σ) ≃ Option (Cycles σ) where
  toFun := descend (place 0 σ) (Fin.cases none (fun i => some (classOf σ i))) (by
    intro i
    cases i using Fin.cases <;> simp [place])
  invFun := fun
    | none => classOf (place 0 σ) 0
    | some c => retain 0 σ c
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro i
    cases i using Fin.cases <;> rfl
  right_inv := by
    rintro (_ | c)
    · rfl
    · exact Quotient.inductionOn c fun _ => rfl

private def oldCycle (p : Fin n) (σ : Perm (Fin n)) :
    Cycles (place p.succ σ) ≃ Cycles σ where
  toFun := descend (place p.succ σ) (Fin.cases (classOf σ p) (classOf σ)) (by
    intro i
    cases i using Fin.cases with
    | zero => simp [place]
    | succ i =>
      by_cases eq : σ i = p
      · subst p; simp [place]
      · simp [place, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (show (σ i).succ ≠ p.succ from fun h => eq (Fin.succ_injective _ h))])
  invFun := retain p.succ σ
  left_inv := by
    intro c
    refine Quotient.inductionOn c ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      change classOf (place p.succ σ) p.succ = classOf _ 0
      exact classOf_apply (place p.succ σ) 0
    | succ i => rfl
  right_inv c := Quotient.inductionOn c fun _ => rfl

theorem count_insert (p : Fin (n+1)) (σ : Perm (Fin n)) :
    count (Perm.decomposeFin.symm (p,σ)) = count σ + if p = 0 then 1 else 0 := by
  cases p using Fin.cases with
  | zero => exact (Fintype.card_congr (ownCycle σ)).trans (by simp [count])
  | succ p => simpa only [Fin.succ_ne_zero, ite_false, add_zero] using
      Fintype.card_congr (oldCycle p σ)

theorem rising {A : Type} [CommSemiring A] (n : ℕ) (x : A) :
    ∑ σ : Perm (Fin n), x ^ count σ = ∏ j ∈ range n, (x+j) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type, sum_comm,
      prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.sum_univ_succ]
    simp only [count_insert, ite_true, Fin.succ_ne_zero, ite_false, add_zero, pow_succ,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end GraphCounting.Wilf.Insertion.Upper
