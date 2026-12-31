module

public import GraphCounting.Wilf.AllowedDegrees
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Reflection at a fixed prefix, §12.2

Zero increments let the walk run over all labels in order. The two
moving vertices, their common neighbors and their common nonneighbors
all give zero. Thus the first nonzero level is reached at exactly the
same exclusive neighbor as in the compressed walk.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reflection

open Finset
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)

def bit (i j : Fin n) : ℤ := if G.Adj i j then 1 else 0

theorem bit_sum (i : Fin n) : ∑ j, bit G i j = (G.degree i : ℤ) := by
  simp only [bit, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, SimpleGraph.degree,
    SimpleGraph.neighborFinset_eq_filter]

def away (i : Fin n) := i ≠ u ∧ i ≠ v

def increment (i : Fin n) := if away u v i then bit G u i - bit G v i else 0

def walk (k : ℕ) := ∑ i : Fin n, if i.val < k then increment G u v i else 0

theorem walk_zero : walk G u v 0 = 0 := by simp [walk]

theorem walk_step (k : ℕ) (hk : k < n) :
    walk G u v (k+1) = walk G u v k + increment G u v ⟨k,hk⟩ := by
  have term (i : Fin n) :
      (if i.val < k+1 then increment G u v i else 0) =
        (if i.val < k then increment G u v i else 0) +
        (if i = ⟨k,hk⟩ then increment G u v i else 0) := by
    have : (⟨k,hk⟩ : Fin n).val = k := rfl
    split_ifs <;> omega
  rw [walk,walk]
  simp only [term,sum_add_distrib,Fintype.sum_ite_eq']

theorem walk_end (ne : u ≠ v) :
    walk G u v n = (G.degree u : ℤ) - G.degree v := by
  have term (i : Fin n) : increment G u v i =
      bit G u i - bit G v i +
        (if i = u then bit G u v else 0) - (if i = v then bit G u v else 0) := by
    by_cases hu : i = u
    · subst i
      simp [increment,away,ne,bit,G.adj_comm (u := v) (v := u)]
    by_cases hv : i = v
    · subst i
      simp [increment,away,ne.symm,bit]
    simp [increment,away,hu,hv]
  simp only [walk, Fin.isLt, ite_true,term,sum_sub_distrib,sum_add_distrib,bit_sum,
    Fintype.sum_ite_eq',add_sub_cancel_right]

/-- Swap the endpoints u,v on the star centered at each eligible i. -/
def index (k : ℕ) (x i : Fin n) :=
  if i.val < k ∧ away u v i then Equiv.swap u v x else x

def reflect (k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := G.Adj (index u v k i j) (index u v k j i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => G.loopless.irrefl _⟩

theorem index_away {i : Fin n} (hi : away u v i) (k : ℕ) (j : Fin n) :
    index u v k i j = i := by simp [index,Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]

theorem index_twice (k : ℕ) (i j : Fin n) :
    index u v k (index u v k i j) (index u v k j i) = i := by
  by_cases hj : away u v j
  · rw [index_away u v hj]
    unfold index
    split <;> simp
  · simp only [index,away] at *
    rcases not_and_or.mp hj with h | h
    · simp_all
    · simp_all

theorem reflect_twice (k : ℕ) : reflect (reflect G u v k) u v k = G := by
  ext i j
  change G.Adj (index u v k (index u v k i j) (index u v k j i))
    (index u v k (index u v k j i) (index u v k i j)) ↔ _
  rw [index_twice,index_twice]

theorem bit_reflect (k : ℕ) (i j : Fin n) :
    bit (reflect G u v k) i j = bit G (index u v k i j) (index u v k j i) := by
  by_cases h : G.Adj (index u v k i j) (index u v k j i) <;> simp [bit,reflect,h]

theorem reflect_source (k : ℕ) :
    ((reflect G u v k).degree u : ℤ) = G.degree u - walk G u v k := by
  rw [← bit_sum, ← bit_sum, walk, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [bit_reflect]
  by_cases h : away u v j <;> by_cases hj : j.val < k <;>
    simp [index,increment,h,hj,show ¬away u v u by simp [away]]

theorem reflect_target (k : ℕ) :
    ((reflect G u v k).degree v : ℤ) = G.degree v + walk G u v k := by
  rw [← bit_sum, ← bit_sum, walk, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [bit_reflect]
  by_cases h : away u v j <;> by_cases hj : j.val < k <;>
    simp [index,increment,h,hj,show ¬away u v v by simp [away]]

theorem reflect_away {i : Fin n} (hi : away u v i) (k : ℕ) :
    (reflect G u v k).degree i = G.degree i := by
  apply Int.ofNat_inj.mp
  rw [← bit_sum, ← bit_sum]
  by_cases lt : i.val < k
  · exact Fintype.sum_equiv (Equiv.swap u v) _ _ fun j => by
      rw [bit_reflect,index_away u v hi]
      simp only [index,ite_eq_left (And.intro lt hi)]
  · exact sum_congr rfl fun j _ => by
      rw [bit_reflect,index_away u v hi]
      simp [index,lt]

theorem reflected_walk {k l : ℕ} (le : l ≤ k) :
    walk (reflect G u v k) u v l = -walk G u v l := by
  rw [walk, walk, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < l
  · by_cases a : away u v i
    · simp [increment,h,a,bit_reflect,index,h.trans_le le,
        show ¬away u v u by simp [away],show ¬away u v v by simp [away]]
    · simp [increment,h,a]
  · simp [h]

end GraphCounting.Wilf.Degrees.Reflection
