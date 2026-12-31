module

public import GraphCounting.Wilf.DegreeReflection

/-! # First visits and inverse transfers

The inverse search uses the negative level. Agreement of both walks up
to the first hit, with signs reversed, suffices to prove that the second
reflection uses exactly the original prefix.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reflection

open scoped Classical

/-- Search in label order. The sentinel n is outside the search range. -/
def first (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :=
  ((List.range n).filter fun k => decide (p k)).getD 0 n

variable {n : ℕ} {p : ℕ → Prop} [DecidablePred p]

theorem first_spec (occurs : ∃ i < n, p i) :
    first n p < n ∧ p (first n p) ∧ ∀ j < n, p j → first n p ≤ j := by
  let ok (i : ℕ) := decide (p i)
  have iff (i : ℕ) : i ∈ (List.range n).filter ok ↔ i < n ∧ p i := by simp [ok]
  have sorted := (List.pairwise_lt_range (n := n)).filter ok
  change ((List.range n).filter ok).getD 0 n < n ∧ _
  unfold first
  change _ ∧ p (((List.range n).filter ok).getD 0 n) ∧
    ∀ j < n, p j → ((List.range n).filter ok).getD 0 n ≤ j
  cases eq : (List.range n).filter ok with
  | nil =>
    obtain ⟨i,hi,h⟩ := occurs
    have := (iff i).mpr ⟨hi,h⟩
    simp [eq] at this
  | cons i l =>
    have prop := (iff i).mp (by rw [eq]; exact List.mem_cons_self)
    refine ⟨prop.1,prop.2,?_⟩
    intro j hj h
    have mem := (iff j).mpr ⟨hj,h⟩
    rw [eq] at sorted mem
    rcases List.mem_cons.mp mem with rfl | hmem
    · exact Nat.le_refl _
    · exact ((List.pairwise_cons.mp sorted).1 j hmem).le

variable (G : SimpleGraph (Fin n)) (u v : Fin n) (c : ℤ)

def visit := first (n+1) (fun k => walk G u v k = c)

def transfer := reflect G u v (visit G u v c)

theorem reaches (positive : 0 < c) (k : ℕ) (le : k ≤ n) (level : c ≤ walk G u v k) :
    ∃ j ≤ k, walk G u v j = c := by
  induction k with
  | zero => rw [walk_zero] at level; omega
  | succ k ih =>
    by_cases prev : c ≤ walk G u v k
    · obtain ⟨j,hj,h⟩ := ih (by omega) prev
      exact ⟨j,by omega,h⟩
    · have bound : increment G u v ⟨k,le⟩ ≤ 1 := by
        unfold increment bit
        split_ifs <;> omega
      have := walk_step G u v k le
      exact ⟨k+1, Nat.le_refl _, by omega⟩

variable {G u v c}

theorem visit_spec (ne : u ≠ v) (positive : 0 < c)
    (gap : c ≤ (G.degree u : ℤ) - G.degree v) :
    visit G u v c ≤ n ∧ walk G u v (visit G u v c) = c ∧
      ∀ k ≤ n, walk G u v k = c → visit G u v c ≤ k := by
  rw [← walk_end G u v ne] at gap
  obtain ⟨k,hk,h⟩ := reaches G u v c positive n (Nat.le_refl _) gap
  obtain ⟨lt,hit,least⟩ := first_spec (n := n+1) (p := fun j => walk G u v j = c)
    ⟨k,Nat.lt_succ_of_le hk,h⟩
  exact ⟨Nat.le_of_lt_succ lt,hit,fun i le => least i (Nat.lt_succ_of_le le)⟩

/-- The reflected walk reaches −c for the first time at the same index. -/
theorem visit_inverse (ne : u ≠ v) (positive : 0 < c)
    (gap : c ≤ (G.degree u : ℤ) - G.degree v) :
    visit (transfer G u v c) u v (-c) = visit G u v c := by
  obtain ⟨le,hit,least⟩ := visit_spec ne positive gap
  have neg (j : ℕ) (hj : j ≤ visit G u v c) :
      walk (transfer G u v c) u v j = -walk G u v j :=
    reflected_walk G u v hj
  have h := (neg _ (Nat.le_refl _)).trans (congrArg Neg.neg hit)
  obtain ⟨lt,hit',least'⟩ := first_spec (n := n+1)
    (p := fun j => walk (transfer G u v c) u v j = -c)
    ⟨_,Nat.lt_succ_of_le le,h⟩
  have hi := least' _ (Nat.lt_succ_of_le le) h
  apply le_antisymm hi
  apply least _ (Nat.le_of_lt_succ lt)
  exact neg_injective ((neg _ hi).symm.trans hit')

theorem undo (ne : u ≠ v) (positive : 0 < c)
    (gap : c ≤ (G.degree u : ℤ) - G.degree v) :
    transfer (transfer G u v c) u v (-c) = G := by
  rw [transfer, visit_inverse ne positive gap, transfer, reflect_twice]

end GraphCounting.Wilf.Degrees.Reflection
