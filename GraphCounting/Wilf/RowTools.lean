module

public import GraphCounting.Wilf.Windows

/-! # Local tests for tracks in a row of a computation -/

@[expose] public section

namespace GraphCounting.Wilf.Windows

open Tiles

variable {m : ℕ} {α β : Type}

def project (f : α → β) (w : Triple α) : Triple β :=
  (w.1.map f, f w.2.1, w.2.2.map f)

@[simp] theorem project_window (f : α → β) (row : Fin m → α) (j : Fin m) :
    project f (window row j) = window (fun i => f (row i)) j := by
  unfold project window
  split <;> split <;> rfl

/-- Induction along an axis with no side-length special cases. -/
theorem axis_induction (P : Fin m → Prop)
    (start : ∀ j, j.val = 0 → P j)
    (next : ∀ i j, i.val + 1 = j.val → P i → P j) (j : Fin m) : P j := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero => exact start _ rfl
  | succ j ih => exact next ⟨j,by omega⟩ _ rfl (ih (by omega))

/-- All cells of a row carry the same summary of the symbols at the heads. -/
def Broadcast (f : α → β) (w : Triple α) : Prop :=
  ∀ b, w.2.2 = some b → f w.2.1 = f b

theorem broadcast_iff (f : α → β) (row : Fin m → α) :
    (∀ j, Broadcast f (window row j)) ↔ ∀ i j, f (row i) = f (row j) := by
  constructor
  · intro h
    have atZero (z : Fin m) (hz : z.val = 0) : ∀ j, f (row z) = f (row j) := by
      apply axis_induction
      · intro j hj
        rw [show z = j from Fin.ext (hz.trans hj.symm)]
      · intro i j he e
        refine e.trans (h i (row j) ?_)
        simp only [window, dite_eq_right (show i.val + 1 ≠ m by omega)]
        exact congrArg (fun x => some (row x)) (Fin.ext he)
    intro i j
    have all := atZero ⟨0,Nat.zero_lt_of_lt i.isLt⟩ rfl
    exact (all i).symm.trans (all j)
  · intro h i b hb
    unfold window at hb
    dsimp only at hb
    split at hb
    · contradiction
    · obtain rfl := Option.some.inj hb
      exact h _ _

theorem population_first (A : Square m α) (ℓ : ℕ) (test : α → Bool)
    (z : Fin m) (hz : z.val = 0) :
    population ℓ (fun r _ a => r.first && test a) A =
      (Finset.univ.filter fun j => test (A z j)).card := by
  refine Finset.card_bij' (fun ij _ => ij.2) (fun j _ => (z,j)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boundary, Bool.and_eq_true,
      decide_eq_true_eq] at h ⊢
    rw [show z = i from Fin.ext (hz.trans h.1.symm)]
    exact h.2
  · intro j h
    simpa [boundary, hz] using h
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, boundary, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact Prod.ext (Fin.ext (hz.trans h.1.symm)) rfl
  · exact fun _ _ => rfl

end GraphCounting.Wilf.Windows
