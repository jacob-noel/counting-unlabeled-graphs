module

public import GraphCounting.Wilf.DegreeLayoutParams
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Adjoining the prescribed rows to the middle graph

A disjoint sum of labels isolates the three kinds of vertices. Their
degree equations follow from the two length bounds and the cyclic
load calculation.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Layout

open Finset
open scoped Classical

abbrev Labels (s T : ℕ) := (Fin s ⊕ Fin T) ⊕ Fin 1

variable {n s T a k d : ℕ}

def adjacent (n s k d : ℕ) (H : SimpleGraph (Fin T)) : Labels s T → Labels s T → Prop
  | .inl (.inl _), .inl (.inl _) => False
  | .inl (.inl i), .inl (.inr j) | .inl (.inr j), .inl (.inl i) =>
    marked (i.val * q n k d) (q n k d) j
  | .inl (.inr i), .inl (.inr j) => H.Adj i j
  | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => (n-1)/2 < d
  | .inl (.inr j), .inr _ | .inr _, .inl (.inr j) => marked (s * q n k d) (e n s d) j
  | .inr _, .inr _ => False

namespace Params

variable (p : Params n s T a k d) (H : SimpleGraph (Fin T))

def labels : Labels s T ≃ Fin n :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv).trans
    (finCongr p.size.symm)

def start (i : Fin s) := p.labels (.inl (.inl i))

def middle : Fin T ↪ Fin n where
  toFun i := p.labels (.inl (.inr i))
  inj' := fun _ _ h => Sum.inr.inj (Sum.inl.inj (p.labels.injective h))

def lastVertex := p.labels (.inr 0)

theorem start_val (i : Fin s) : (p.start i).val = i.val := rfl

theorem middle_val (i : Fin T) : (p.middle i).val = s+i.val := rfl

theorem last_val : p.lastVertex.val = n-1 := by
  change s+T+0 = n-1
  have := p.size
  omega

def graph : SimpleGraph (Fin n) where
  Adj i j := adjacent n s k d H (p.labels.symm i) (p.labels.symm j)
  symm := by
    constructor
    intro i j
    rcases p.labels.symm i with (i|i)|i <;> rcases p.labels.symm j with (j|j)|j <;>
      first | exact fun h => h | exact fun h => H.symm.symm _ _ h
  loopless := by
    constructor
    intro i
    rcases p.labels.symm i with (i|i)|i <;> simp [adjacent]

theorem graph_adj (i j : Labels s T) :
    (p.graph H).Adj (p.labels i) (p.labels j) ↔ adjacent n s k d H i j := by
  simp [graph]

theorem start_middle (i : Fin s) (j : Fin T) :
    (p.graph H).Adj (p.start i) (p.middle j) ↔ marked (i.val*q n k d) (q n k d) j :=
  p.graph_adj H (.inl (.inl i)) (.inl (.inr j))

theorem graph_middle : (p.graph H).comap p.middle = H := by
  ext i j
  exact p.graph_adj H (.inl (.inr i)) (.inl (.inr j))

def flag (q : Prop) : ℕ := if q then 1 else 0

private theorem flag_marked (start q : ℕ) (i : Fin T) :
    flag (marked start q i) = entry start q i := by
  by_cases h : marked start q i <;> simp [flag,entry,h]

private theorem flag_high : flag ((n-1)/2 < d) = delta n d := by
  by_cases h : (n-1)/2 < d <;> simp [flag,delta,h]

private theorem degree_sum {m : ℕ} (G : SimpleGraph (Fin m)) (i : Fin m) :
    G.degree i = ∑ j, flag (G.Adj i j) := by
  simp [flag,SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem degree_at (i : Labels s T) :
    (p.graph H).degree (p.labels i) =
      ((∑ j : Fin s, flag (adjacent n s k d H i (.inl (.inl j)))) +
        ∑ j : Fin T, flag (adjacent n s k d H i (.inl (.inr j)))) +
        flag (adjacent n s k d H i (.inr 0)) := by
  rw [degree_sum, ← p.labels.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fin.sum_univ_one]
  simp only [p.graph_adj]

theorem degree_start (i : Fin s) : (p.graph H).degree (p.start i) = k := by
  rw [start,degree_at]
  simp only [adjacent,flag_marked,flag_high,show flag False = 0 by simp [flag],sum_const_zero,zero_add]
  exact (congrArg (· + delta n d)
    (row_count (i.val*q n k d) p.positive p.q_fit)).trans p.q_eq

theorem degree_last : (p.graph H).degree p.lastVertex = d := by
  rw [lastVertex,degree_at]
  simp only [adjacent,flag_marked,flag_high,show flag False = 0 by simp [flag],add_zero,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [add_comm]
  exact (congrArg (· + s * delta n d)
    (row_count (s*q n k d) p.positive p.e_fit)).trans p.e_eq

theorem degree_middle (targeted : Reflection.degrees H = beta n s T k d)
    (i : Fin T) : (p.graph H).degree (p.middle i) = k := by
  change (p.graph H).degree (p.labels (.inl (.inr i))) = _
  rw [degree_at]
  simp only [adjacent,flag_marked]
  rw [← degree_sum,add_right_comm]
  have load_eq := supplied s i p.q_fit p.e_fit
  change ((∑ j : Fin s, entry (j.val*q n k d) (q n k d) i) +
    entry (s*q n k d) (e n s d) i) + H.degree i = k
  rw [← load_eq, show H.degree i = beta n s T k d i from congrFun targeted i]
  exact Nat.add_sub_of_le (load_cap _ i p.fits)

end Params

end GraphCounting.Wilf.Degrees.Layout
