module

public import GraphCounting.Wilf.Graphs
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Data.Fintype.Pi

/-! # One certificate per graph–automorphism pair

The first block stores the strict upper triangle in row-major order with
zero padding. The second block stores the permutation matrix.
-/

@[expose] public section

namespace GraphCounting.Wilf.Certificate

open Cslib.BitString

abbrev Square (n : ℕ) := Fin n → Fin n → Bool
abbrev Tables (n : ℕ) := Fin 2 → Square n

/-- Finite view of the two row-major matrices on the certificate tape. -/
def view (n : ℕ) : (Fin (2 * (n * n)) → Bool) ≃ Tables n :=
  blocksEquiv.trans (Equiv.piCongrRight fun _ => blocksEquiv)

variable {n : ℕ}

/-- Read an unordered pair from its upper-triangular entry. -/
def edge (A : Square n) (i j : Fin n) : Bool := A i j || A j i

/-- A total relation that preserves and reflects equality gives a bijection
on a finite set. The last test expresses invariance of adjacency. -/
structure Valid (A P : Square n) : Prop where
  upper : ∀ i j, A i j = true → i < j
  total : ∀ i, ∃ j, P i j = true
  agrees : ∀ i j k l, P i j = true → P k l = true →
    (i = k ↔ j = l) ∧ edge A i k = edge A j l

theorem Valid.permutation {A P : Square n} (h : Valid A P) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, P i j = true ↔ σ i = j := by
  choose f hf using h.total
  have inj : Function.Injective f := fun i k e => (h.agrees _ _ _ _ (hf i) (hf k)).1.mpr e
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i j
  change P i j = true ↔ f i = j
  exact ⟨fun hij => (h.agrees _ _ _ _ (hf i) hij).1.mp rfl, fun e => e ▸ hf i⟩

def Valid.graph {A P : Square n} (h : Valid A P) : SimpleGraph (Fin n) where
  Adj i j := edge A i j = true
  symm := ⟨fun i j e => by simpa only [edge, Bool.or_comm] using e⟩
  loopless := ⟨by
    intro i e
    exact lt_irrefl i (h.upper i i (by simpa only [edge, Bool.or_self] using e))⟩

open Classical in
noncomputable def tables (p : AutPairs n) : Tables n :=
  fun b i j => if b = 0 then decide (i < j ∧ p.val.2.Adj i j) else decide (p.val.1 i = j)

@[simp] theorem stored (p : AutPairs n) (i j : Fin n) :
    tables p 0 i j = true ↔ i < j ∧ p.val.2.Adj i j := by
  classical
  simp [tables]

@[simp] theorem adj (p : AutPairs n) (i j : Fin n) :
    edge (tables p 0) i j = true ↔ p.val.2.Adj i j := by
  simp only [edge, Bool.or_eq_true, stored, p.val.2.adj_comm j i, ← or_and_right]
  exact ⟨And.right, fun h => ⟨lt_or_gt_of_ne h.ne, h⟩⟩

@[simp] theorem perm (p : AutPairs n) (i j : Fin n) :
    tables p 1 i j = true ↔ p.val.1 i = j := by
  classical
  simp [tables]

theorem valid_tables (p : AutPairs n) : Valid (tables p 0) (tables p 1) where
  upper i j e := ((stored p i j).mp e).1
  total i := ⟨p.val.1 i, (perm p i _).mpr rfl⟩
  agrees i j k l hij hkl := by
    obtain rfl := (perm p i j).mp hij
    obtain rfl := (perm p k l).mp hkl
    exact ⟨p.val.1.injective.eq_iff.symm,
      Bool.eq_iff_iff.mpr (by simp only [adj]; exact (p.property i k).symm)⟩

theorem tables_injective : Function.Injective (tables (n := n)) := by
  intro p q e
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.Perm.ext
    intro i
    exact (perm p i _).mp (by rw [e]; exact (perm q i _).mpr rfl)
  · apply SimpleGraph.ext
    funext i j
    exact propext (by rw [← adj p, ← adj q, e])

theorem valid_iff (w : Tables n) :
    Valid (w 0) (w 1) ↔ ∃ p : AutPairs n, tables p = w := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := h.permutation
    have preserves : Fixes σ h.graph := by
      intro i j
      have e := (h.agrees i (σ i) j (σ j) ((hσ _ _).mpr rfl) ((hσ _ _).mpr rfl)).2
      exact (congrArg (· = true) e.symm).to_iff
    refine ⟨⟨(σ, h.graph), preserves⟩, ?_⟩
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · funext i j
      apply Bool.eq_iff_iff.mpr
      rw [stored]
      change (i < j ∧ edge (w 0) i j = true) ↔ w 0 i j = true
      rw [edge, Bool.or_eq_true]
      exact ⟨fun ⟨lt,e⟩ => e.resolve_right (fun t => lt_asymm lt (h.upper j i t)),
        fun e => ⟨h.upper i j e, Or.inl e⟩⟩
    · funext i j
      exact Bool.eq_iff_iff.mpr ((perm _ i j).trans (hσ i j).symm)
  · rintro ⟨p, rfl⟩
    exact valid_tables p

end GraphCounting.Wilf.Certificate
