module

public import GraphCounting.Wilf.DegreeNetwork
public import GraphCounting.Wilf.InsertionStripSpace
public import GraphCounting.Wilf.LocalDivisionSpace
public import GraphCounting.Wilf.LocalDivisionBudget

/-! # Space at the five boundaries of the degree calculation

The bound on a prefix uses one completing leaf. For the empty prefix
the root alone suffices, including at an empty set of retained patterns.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open LocalDivision LocalDivision.Unrestricted Finset Fourier
open scoped Classical

private theorem fibres {I : Type} {J : I → Type} [Fintype I] [∀ i, Fintype (J i)]
    {u v : ℕ} (hi : Fintype.card I ≤ u) (hj : ∀ i, Fintype.card (J i) ≤ v) :
    Fintype.card (Σ i, J i) ≤ u*v := by
  rw [Fintype.card_sigma]
  refine (sum_le_sum (s := univ) (fun i _ => hj i)).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hi

variable {n k h r : ℕ}

private theorem shape_bound (hn : n < h) : Fintype.card (Shape n) ≤ h^n := by
  have eq := Fintype.card_le_of_injective _ (multiplicity_unique (n := n))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at eq
  exact eq.trans (Nat.pow_le_pow_left hn _)

private theorem choices {X : Type} [Fintype X] (σ : Equiv.Perm (Fin n))
    (le : Fintype.card X ≤ h) : Fintype.card (Cycles σ → X) ≤ h^n := by
  have inj : Function.Injective (fun f : Cycles σ → X => f ∘ classOf σ) :=
    fun _ _ eq => funext fun c => by simpa using congrFun eq c.out
  have eq := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun (α := Fin n), Fintype.card_fin] at eq
  exact eq.trans (Nat.pow_le_pow_left le _)

/-- One bound shared by all roots and leaves. The pattern rank occurs
only in the two families which actually carry a pattern. -/
def states (n h r : ℕ) := h^(4*n+1) * 2^r

structure Ranges (n k h r : ℕ) [Fact h.Prime] : Prop where
  input : Fintype.card (Start n (blockSize n k) k) ≤ states n h r
  both : Fintype.card (Both n (blockSize n k) k h) ≤ states n h r
  empty : Fintype.card (EmptyAt n h) ≤ states n h r
  rows : Fintype.card (Rows n h) ≤ states n h r
  columns : Fintype.card (Columns n h) ≤ states n h r
  tuple : Fintype.card (Tuple n (ZMod h)) ≤ states n h r

variable [Fact h.Prime]

theorem ranges (hn : n < h) (hk : 0 < k) (mid : 2*k ≤ n-1) (ok : fits n k r) :
    Ranges n k h r := by
  have hp : 0 < h := by omega
  have q : 0 < 2^r := by positivity
  have sides : Fintype.card (Sides n) ≤ h^(n+n) := by
    rw [pow_add]
    exact fibres (shape_bound hn) fun s => choices (rep s) (by rw [Fintype.card_bool]; omega)
  have rank (b : Sides n) : Fintype.card (Retained (blockSize n k) k b) ≤ 2^r := by
    rw [Fintype.card_subtype]
    exact enough hk mid ok b.2
  have grid (b : Sides n) : Fintype.card (GridAt h b) ≤ h^n :=
    choices _ (ZMod.card h).le
  have empty := fibres sides grid
  rw [← pow_add] at empty
  have ty : Fintype.card (Tuple n (ZMod h)) = h^(n+1) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have small (m : ℕ) (hm : m ≤ 4*n+1) : h^m ≤ states n h r :=
    (Nat.pow_le_pow_right hp hm).trans (Nat.le_mul_of_pos_right _ q)
  constructor
  · exact (fibres sides rank).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega)))
  · refine (fibres sides (J := fun b => Retained (blockSize n k) k b × GridAt h b)
      (v := 2^r * h^n) (fun b => by
        rw [Fintype.card_prod]; exact Nat.mul_le_mul (rank b) (grid b))).trans ?_
    rw [mul_comm (2^r), ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega))
  · exact empty.trans (small _ (by omega))
  · rw [Fintype.card_prod, ty]
    exact (Nat.mul_le_mul_right _ empty).trans (by rw [← pow_add]; exact small _ (by omega))
  · rw [Fintype.card_prod, ty]
    exact (Nat.mul_le_mul_right _ (shape_bound hn)).trans (by rw [← pow_add]; exact small _ (by omega))
  · exact ty.trans_le (small _ (by omega))

end GraphCounting.Wilf.Insertion.Strip.Table
