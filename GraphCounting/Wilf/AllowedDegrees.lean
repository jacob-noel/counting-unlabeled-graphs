module

public import GraphCounting.Wilf.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Isomorphism classes with allowed degrees

The input word has one bit per possible degree. The unrestricted graph
quotient remains the ambient set, so changing the degree test changes only
the subset being counted. Burnside's formula restricts to this subset.
-/

@[expose] public section

namespace GraphCounting.Wilf

open scoped Classical
open SimpleGraph MulAction

namespace Degrees

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

def Passes (S : ℕ → Prop) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, S (G.degree v)

theorem passes_iff (S : ℕ → Prop) (e : G ≃g H) : Passes S G ↔ Passes S H := by
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    exact (e.degree_eq v).symm ▸ h v
  · intro h v
    exact (e.degree_eq v) ▸ h (e v)

/-- The test descends without choosing a preferred labeling. -/
def Allowed (S : ℕ → Prop) : Quotient (graphIso n) → Prop :=
  Quotient.lift (Passes S) fun _ _ ⟨e⟩ => propext (passes_iff S e)

noncomputable def count (n : ℕ) (S : ℕ → Prop) : ℕ :=
  Nat.card {q : Quotient (graphIso n) // Allowed S q}

theorem count_congr {S T : ℕ → Prop} (h : ∀ d < n, S d ↔ T d) :
    count n S = count n T := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro q
  induction q using Quotient.inductionOn with
  | _ G =>
    exact forall_congr' fun v => h _ (by simpa using G.degree_lt_card_verts v)

theorem count_le (n : ℕ) (S : ℕ → Prop) : count n S ≤ u n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem unrestricted (n : ℕ) : count n (fun _ => True) = u n := by
  apply Nat.card_congr
  apply Equiv.subtypeUnivEquiv
  intro q
  induction q using Quotient.inductionOn with
  | _ G => exact fun _ => trivial

abbrev Selected (n : ℕ) (S : ℕ → Prop) := {G : SimpleGraph (Fin n) // Passes S G}

variable (S : ℕ → Prop)

local instance relabel (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Selected n S) where
  smul σ x := ⟨x.val.comap σ.symm, (passes_iff S (Iso.comap σ.symm x.val)).mpr x.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem same_orbit (x y : Selected n S) :
    orbitRel (Equiv.Perm (Fin n)) (Selected n S) x y ↔ Nonempty (x.val ≃g y.val) := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨Iso.comap σ.symm y.val⟩
  · rintro ⟨e⟩
    exact ⟨e.toEquiv.symm, Subtype.ext (SimpleGraph.ext
      (funext fun _ => funext fun _ => propext e.map_adj_iff))⟩

private def toClass :
    Quotient (orbitRel (Equiv.Perm (Fin n)) (Selected n S)) →
      {q : Quotient (graphIso n) // Allowed S q} :=
  Quotient.lift (fun x => ⟨Quotient.mk _ x.val, x.property⟩)
    fun x y h => Subtype.ext (Quotient.sound ((same_orbit S x y).mp h))

private theorem toClass_bijective (n : ℕ) : Function.Bijective (toClass (n := n) S) := by
  constructor
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ x y =>
      intro h
      exact Quotient.sound ((same_orbit S x y).mpr (Quotient.exact (congrArg Subtype.val h)))
  · rintro ⟨q, h⟩
    induction q using Quotient.inductionOn with
    | _ G => exact ⟨Quotient.mk _ ⟨G, h⟩, rfl⟩

private theorem fixed_iff (σ : Equiv.Perm (Fin n)) (x : Selected n S) :
    x ∈ fixedBy (Selected n S) σ ↔ Fixes σ x.val := by
  change σ • x = x ↔ _
  rw [Subtype.ext_iff]
  change x.val.comap σ.symm = x.val ↔ _
  constructor
  · intro h i j
    have e := congrArg (fun G : SimpleGraph (Fin n) => G.Adj (σ i) (σ j)) h
    simpa using (Iff.of_eq e).symm
  · intro h
    refine SimpleGraph.ext (funext fun i => funext fun j => propext ?_)
    simpa using (h (σ.symm i) (σ.symm j)).symm

/-- The integer identity used in (11.2), before grouping the fixed graphs. -/
theorem burnside (n : ℕ) :
    n.factorial * count n S =
      ∑ σ : Equiv.Perm (Fin n), Nat.card {x : Selected n S // Fixes σ x.val} := by
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Selected n S)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [Nat.mul_comm, count, ← Nat.card_congr (Equiv.ofBijective _ (toClass_bijective S n)),
    Nat.card_eq_fintype_card, ← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fixed_iff S σ))

end Degrees

/-- Theorem 1.3 uses the input word itself, including its length. -/
noncomputable def R (bits : List Bool) : ℕ :=
  Degrees.count bits.length (fun d => bits[d]? = some true)

end GraphCounting.Wilf
