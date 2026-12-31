module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Ordinary unlabelled simple graphs and automorphism pairs. -/

@[expose] public section

namespace GraphCounting.Wilf

/-- Isomorphism of simple undirected graphs, with no marked vertices. -/
def graphIso (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨f⟩ => ⟨f.symm⟩
    trans := fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩
  }

/-- Wilf's sequence, defined directly by isomorphism classes. -/
noncomputable def u (n : ℕ) : ℕ := Nat.card (Quotient (graphIso n))

/-- A putative automorphism must preserve both edges and nonedges. -/
def Fixes {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j

/-- A labelled graph together with an automorphism on its vertices. -/
abbrev AutPairs (n : ℕ) :=
  {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) // Fixes p.1 p.2}

section Relabelling

open MulAction

/-- Relabelling by σ reads the old adjacency matrix at the inverse labels. -/
local instance relabel (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) where
  smul σ G := G.comap σ.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem orbitRel_eq_graphIso (n : ℕ) :
    orbitRel (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) = graphIso n := by
  refine Setoid.ext fun G H => ?_
  rw [orbitRel_apply, mem_orbit_iff]
  change (∃ σ : Equiv.Perm (Fin n), H.comap σ.symm = G) ↔ Nonempty (G ≃g H)
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ.symm, Iff.rfl⟩⟩
  · rintro ⟨f⟩
    refine ⟨f.toEquiv.symm, SimpleGraph.ext ?_⟩
    exact funext fun _ => funext fun _ => propext f.map_adj_iff

private theorem fixedBy_iff_fixes {n : ℕ} (σ : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) : G ∈ fixedBy (SimpleGraph (Fin n)) σ ↔ Fixes σ G := by
  change G.comap σ.symm = G ↔ _
  constructor
  · intro h i j
    have he := congrArg (fun H : SimpleGraph (Fin n) => H.Adj (σ i) (σ j)) h
    simpa using (Iff.of_eq he).symm
  · intro h
    refine SimpleGraph.ext (funext fun i => funext fun j => propext ?_)
    simpa using (h (σ.symm i) (σ.symm j)).symm

/-- Burnside's formula for the number of isomorphism classes. -/
theorem burnside (n : ℕ) :
    n.factorial * u n =
    ∑ σ : Equiv.Perm (Fin n), Nat.card {G : SimpleGraph (Fin n) // Fixes σ G} := by
  classical
  rw [Nat.mul_comm, u, ← orbitRel_eq_graphIso]
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (SimpleGraph (Fin n))
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, ← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fixedBy_iff_fixes σ))

end Relabelling

/-- Index the automorphism pairs by their permutation. -/
def autPairsEquiv (n : ℕ) :
    AutPairs n ≃ Σ σ : Equiv.Perm (Fin n), {G : SimpleGraph (Fin n) // Fixes σ G} where
  toFun x := ⟨x.val.1, x.val.2, x.property⟩
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The multiplicity of every isomorphism class is exactly n factorial. -/
theorem card_autPairs (n : ℕ) : Nat.card (AutPairs n) = n.factorial * u n := by
  rw [Nat.card_congr (autPairsEquiv n), Nat.card_sigma, burnside]

/-- Encoding the entire adjacency matrix already gives a quadratic exponent. -/
theorem u_le (n : ℕ) : u n ≤ 2 ^ (n * n) := by
  classical
  calc
    u n ≤ Nat.card (SimpleGraph (Fin n)) :=
      Nat.card_le_card_of_surjective (Quotient.mk (graphIso n)) Quotient.mk_surjective
    _ ≤ Nat.card (Fin n → Fin n → Prop) :=
      Nat.card_le_card_of_injective (fun G => G.Adj) (fun _ _ => SimpleGraph.ext)
    _ = _ := by simp [Nat.card_eq_fintype_card, pow_mul]

theorem u_size (n : ℕ) : (u n).size ≤ n * n + 1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size (u_le n)

end GraphCounting.Wilf
