module

public import GraphCounting.Wilf.InsertionStripDP

/-! # Independent permutations of singleton columns (§12.1)

For every row, choose one of its stars for each group. Reordering the
stars within a group preserves every occupancy, and their assignments
recover all the permutations.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion.Strip
open scoped Classical

variable {a g : ℕ} {ι : Type}

/-- The star indexed by (j,i) belongs to group j and is initially
assigned to row i. -/
structure Groups (f : ι → Fin a) (g : ℕ) where
  atRow : Fin g × Fin a ↪ ι
  assigned : ∀ j i, f (atRow (j,i)) = i

namespace Groups

variable {f : ι → Fin a}

def choose [Fintype ι] (enough : ∀ i, g ≤ hits f i) : Groups f g := by
  have large (i : Fin a) : Fintype.card (Fin g) ≤ Fintype.card {v // f v = i} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact enough i
  let e (i : Fin a) : Fin g ↪ {v // f v = i} :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (large i))
  refine ⟨⟨fun x => (e x.2 x.1).val, ?_⟩, fun j i => (e i j).property⟩
  rintro ⟨j,i⟩ ⟨k,h⟩ eq
  have row : i = h := (e i j).property.symm.trans ((congrArg f eq).trans (e h k).property)
  subst h
  exact Prod.ext ((e i).injective (Subtype.ext eq)) rfl

variable (G : Groups f g)

/-- Extend the group permutations by the identity on the unused stars. -/
def shuffle (p : Fin g → Equiv.Perm (Fin a)) : Equiv.Perm ι :=
  Equiv.Perm.extendDomain (Equiv.prodCongrRight p) (Equiv.ofInjective G.atRow G.atRow.injective)

theorem read (p : Fin g → Equiv.Perm (Fin a)) (j : Fin g) (i : Fin a) :
    f (G.shuffle p (G.atRow (j,i))) = p j i := by
  have h : G.shuffle p (G.atRow (j,i)) = G.atRow (j,p j i) :=
    Equiv.Perm.extendDomain_apply_image (Equiv.prodCongrRight p)
      (Equiv.ofInjective G.atRow G.atRow.injective) (j,i)
  rw [h, G.assigned]

theorem preserves [Fintype ι] (p : Fin g → Equiv.Perm (Fin a)) (i : Fin a) :
    hits (f ∘ G.shuffle p) i = hits f i := by
  rw [hits, hits, card_filter, card_filter]
  exact Equiv.sum_comp (G.shuffle p) (fun v => if f v = i then 1 else 0)

theorem independent : Function.Injective
    (fun p : Fin g → Equiv.Perm (Fin a) => f ∘ G.shuffle p) := by
  intro p q eq
  funext j
  apply Equiv.ext
  intro i
  exact (G.read p j i).symm.trans ((congrFun eq (G.atRow (j,i))).trans (G.read q j i))

end Groups

/-- One full strip provides (a!)^g distinct choices satisfying any
test of the row occupancies that the original assignment passes. -/
theorem row_capacity [Fintype ι] (f : ι → Fin a)
    (enough : ∀ i, g ≤ hits f i) (pass : Fin a → ℕ → Prop)
    (ok : ∀ i, pass i (hits f i)) :
    a.factorial ^ g ≤ Nat.card {h : ι → Fin a // ∀ i, pass i (hits h i)} := by
  let G := Groups.choose enough
  let output (p : Fin g → Equiv.Perm (Fin a)) : {h : ι → Fin a // ∀ i, pass i (hits h i)} :=
    ⟨f ∘ G.shuffle p, fun i => by rw [G.preserves]; exact ok i⟩
  have inj : Function.Injective output := fun _ _ h => G.independent (congrArg Subtype.val h)
  have le := Nat.card_le_card_of_injective output inj
  rwa [Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_fin] at le

end GraphCounting.Wilf.Degrees.Reserve
