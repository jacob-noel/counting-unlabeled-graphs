module

public import GraphCounting.Wilf.AppendixTables
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-! # Permutations and edge-orbit bits in Appendix A

Encode a permutation by its cycle type and a single index within
that class. The additional bits are indexed by the orbits of pairs,
omitting the within-cycle orbits for Z. At fixed type all indices
occupy a single interval of integers.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset GraphCounting.Wilf.Membership

variable {n c : ℕ} {s : Multiset ℕ}

/-- `slotEquiv` identifies the phase indices with unordered edge orbits. -/
def Eligible (w : Mode) (σ : Equiv.Perm (Fin n)) : Type :=
  match w with
  | .all => Slot σ
  | .cross => {a : Slot σ // a.1.1 ≠ a.1.2}

instance (w : Mode) (σ : Equiv.Perm (Fin n)) : Finite (Eligible w σ) := by
  cases w <;> unfold Eligible <;> infer_instance

private def inner (σ : Equiv.Perm (Fin n)) :
    (Σ C : Cycles σ, Fin (slots C C)) ≃ {a : Slot σ // a.1.1 = a.1.2} where
  toFun a := ⟨⟨(a.1,a.1),a.2⟩,rfl⟩
  invFun := by
    rintro ⟨⟨⟨C,D⟩,a⟩,h⟩
    change C = D at h
    subst D
    exact ⟨C,a⟩
  left_inv := by rintro ⟨C,a⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨C,D⟩,a⟩,h⟩
    change C = D at h
    subst D
    rfl

theorem eligible_card (w : Mode) (σ : Equiv.Perm (Fin n)) (h : σ.cycleType.sum = n) :
    Nat.card (Eligible w σ) = w.exponent σ.cycleType := by
  have full : fullType σ = σ.cycleType := by simp [fullType_eq,h]
  have allSlots : Nat.card (Slot σ) = E σ.cycleType := by
    rw [Nat.card_congr (slotEquiv σ), pairOrbits_fullType, full]
  cases w with
  | all => exact allSlots
  | cross =>
    have same : Nat.card {a : Slot σ // a.1.1 = a.1.2} = H σ.cycleType := by
      rw [Nat.card_congr (inner σ).symm,Nat.card_sigma,← full]
      simp [slots,H,fullType,Multiset.map_map]
    rw [Nat.card_eq_fintype_card] at same allSlots
    change Nat.card {a : Slot σ // ¬ a.1.1 = a.1.2} = G σ.cycleType
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,allSlots,same,E,Nat.add_sub_cancel]

abbrev Class (n : ℕ) (s : Multiset ℕ) := {σ : Equiv.Perm (Fin n) // σ.cycleType = s}

abbrev Witness (w : Mode) (n : ℕ) (s : Multiset ℕ) :=
  Σ σ : Class n s, Eligible w σ.val → Bool

theorem orbit_words (w : Mode) (hs : s ∈ types n c) (σ : Class n s) :
    Nat.card (Eligible w σ.val → Bool) = 2^w.exponent s := by
  have total : σ.val.cycleType.sum = n := by rw [σ.property, (mem_types.mp hs).1]
  rw [Nat.card_fun,eligible_card w _ total,σ.property]
  simp

/-- The quotient and remainder on division by 2^e give the class
index and the e orbit bits. The verifier needs only the interval bound. -/
def witnessCode (w : Mode) (hs : s ∈ types n c) :
    Witness w n s ≃ Fin (M n s * 2^w.exponent s) := by
  classical
  have size : Fintype.card (Class n s) = M n s := by
    unfold Class
    rw [Fintype.card_subtype]
    exact classSize_eq hs
  let word (σ : Class n s) : (Eligible w σ.val → Bool) ≃ Fin (2^w.exponent s) := by
    let := Fintype.ofFinite (Eligible w σ.val)
    apply Fintype.equivFinOfCardEq
    rw [← Nat.card_eq_fintype_card]
    exact orbit_words _ hs σ
  exact (Equiv.sigmaCongrRight word).trans <|
    (Equiv.sigmaEquivProd _ _).trans <|
    (Equiv.prodCongr (Fintype.equivFinOfCardEq size) (Equiv.refl _)).trans finProdFinEquiv

theorem table_witnesses (w : Mode) (n c : ℕ) :
    w.table n c = ∑ s ∈ types n c, Nat.card (Witness w n s) := by
  have raw : w.table n c = ∑ σ ∈ fibre n n c, 2^w.exponent σ.cycleType := by
    cases w <;> rfl
  have cover (σ) (hσ : σ ∈ fibre n n c) : σ.cycleType ∈ types n c :=
    mem_types.mpr ⟨(mem_fibre.mp hσ).1, (mem_fibre.mp hσ).2,
      fun _ => Equiv.Perm.two_le_of_mem_cycleType⟩
  rw [raw, sum_classes n n c (fun s => 2^w.exponent s) (types n c) cover
    (fun _ h => ⟨(mem_types.mp h).1,(mem_types.mp h).2.1⟩)]
  refine sum_congr rfl fun s hs => ?_
  rw [Nat.card_sigma]
  simp only [orbit_words w hs,sum_const,card_univ,smul_eq_mul]
  unfold Class
  rw [Fintype.card_subtype]
  rfl

end GraphCounting.Wilf.Appendix
