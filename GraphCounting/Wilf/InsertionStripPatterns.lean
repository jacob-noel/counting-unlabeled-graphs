module

public import GraphCounting.Wilf.InsertionStrips

/-! # Patterns and their realizations

Only a singleton mask loses information. Its symbol is a star, and its
row is one component of the realization. Each orbit outside the strips
retains its bit. The resulting coordinates parametrize all fixed graphs.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

/-- A star is `none`. Each other symbol retains its entire mask. -/
abbrev Symbol (a : ℕ) := Option {m : Finset (Fin a) // m.card ≠ 1}

def symbol (m : Finset (Fin a)) : Symbol a :=
  if h : m.card = 1 then none else some ⟨m,h⟩

abbrev Pattern (side : Cycles σ → Bool) (a : ℕ) :=
  (∀ B : Block side a, Column B → Symbol a) × (Outside side a → Prop)

abbrev Stars (P : Pattern side a) (B : Block side a) := {v : Column B // P.1 B v = none}

abbrev Assignment (P : Pattern side a) := ∀ B : Block side a, Stars P B → Fin a

abbrev Record (side : Cycles σ → Bool) (a : ℕ) := Σ P : Pattern side a, Assignment P

abbrev Fixed (σ : Equiv.Perm (Fin n)) := {G : SimpleGraph (Fin n) // Fixes σ G}

/-- Restore the singled-out row in each star. -/
def mask (P : Pattern side a) (f : Assignment P) (B : Block side a) (v : Column B) :=
  if h : P.1 B v = none then {f B ⟨v,h⟩} else ((P.1 B v).get (Option.ne_none_iff_isSome.mp h)).val

theorem mask_star {P : Pattern side a} (f : Assignment P) (B : Block side a) (v : Stars P B) :
    mask P f B v.val = {f B v} := dite_eq_left v.property

theorem mask_full {P : Pattern side a} (f : Assignment P) (B : Block side a) {v : Column B}
    {m} (h : P.1 B v = some m) : mask P f B v = m.val := by
  simp [mask, h]

theorem symbol_mask (P : Pattern side a) (f : Assignment P) (B : Block side a) (v : Column B) :
    symbol (mask P f B v) = P.1 B v := by
  cases e : P.1 B v with
  | none => simp [mask, e, symbol]
  | some m => rw [mask_full f B e]; simp [symbol, m.property]

/-- Restore an edge when the low end is marked or the high end is unmarked. -/
def edgeBits (R : Record side a) (o : PairOrbit σ) : Prop :=
  Sum.elim (fun p : Cell side a =>
    p.2 ∈ mask R.1 R.2 p.1.1 p.1.2 ↔ p.1.1.1 = false)
    R.1.2 ((positions side a).symm o)

theorem bits_cell (R : Record side a) (B : Block side a) (v : Column B) (i : Fin a) :
    edgeBits R (cellOrbit (⟨B,v⟩,i)) ↔ (i ∈ mask R.1 R.2 B v ↔ B.1 = false) := by
  change edgeBits R (positions side a (.inl (⟨B,v⟩,i))) ↔ _
  rw [edgeBits, Equiv.symm_apply_apply]
  rfl

theorem bits_outside (R : Record side a) (o : Outside side a) : edgeBits R o.val ↔ R.1.2 o := by
  change edgeBits R (positions side a (.inr o)) ↔ _
  rw [edgeBits, Equiv.symm_apply_apply]
  rfl

private theorem masks_eq (R S : Record side a) (h : edgeBits R = edgeBits S)
    (B : Block side a) (v : Column B) : mask R.1 R.2 B v = mask S.1 S.2 B v := by
  ext i
  have e := congrFun h (cellOrbit (⟨B,v⟩,i))
  rw [propext (bits_cell R B v i), propext (bits_cell S B v i)] at e
  cases hb : B.1
  · simpa [hb] using (Iff.of_eq e)
  · apply not_iff_not.mp; simpa [hb] using (Iff.of_eq e)

theorem edgeBits_injective : Function.Injective (edgeBits (side := side) (a := a)) := by
  rintro ⟨P,f⟩ ⟨Q,g⟩ h
  have eq : P = Q := by
    refine Prod.ext (funext fun B => funext fun v => ?_) (funext fun o => ?_)
    · rw [← symbol_mask P f B v, ← symbol_mask Q g B v]
      exact congrArg symbol (masks_eq _ _ h B v)
    · exact propext (((bits_outside ⟨P,f⟩ o).symm.trans
        (Iff.of_eq (congrFun h o.val))).trans (bits_outside ⟨Q,g⟩ o))
  subst Q
  congr 1
  funext B v
  have e : mask P f B v.val = mask P g B v.val := masks_eq _ _ h B v.val
  simpa only [mask_star, singleton_inj] using e

theorem edgeBits_surjective : Function.Surjective (edgeBits (side := side) (a := a)) := by
  intro bits
  let m (B : Block side a) (v : Column B) :=
    univ.filter (fun i : Fin a => bits (cellOrbit (⟨B,v⟩,i)) ↔ B.1 = false)
  let P : Pattern side a := (fun B v => symbol (m B v), fun o => bits o.val)
  have only (B : Block side a) (v : Stars P B) : ∃ i, m B v.val = {i} := by
    apply card_eq_one.mp
    have e : symbol (m B v.val) = none := v.property
    by_contra h
    simp [symbol, h] at e
  let f : Assignment P := fun B v => (only B v).choose
  have restore (B : Block side a) (v : Column B) : mask P f B v = m B v := by
    by_cases h : (m B v).card = 1
    · have hs : P.1 B v = none := by simp [P, symbol, h]
      exact (mask_star f B ⟨v,hs⟩).trans (only B ⟨v,hs⟩).choose_spec.symm
    · exact mask_full f B (m := ⟨m B v,h⟩) (by simp [P, symbol, h])
  refine ⟨⟨P,f⟩, funext fun o => propext ?_⟩
  obtain ⟨⟨⟨B,v⟩,i⟩ | q,rfl⟩ := (positions side a).surjective o
  · refine (bits_cell ⟨P,f⟩ B v i).trans ?_
    change (i ∈ mask P f B v ↔ B.1 = false) ↔ bits (cellOrbit (⟨B,v⟩,i))
    rw [restore]
    cases hb : B.1 <;> simp [m, hb]
  · exact bits_outside ⟨P,f⟩ q

/-- No multiplicity is incurred before the singleton assignments are forgotten. -/
def realize (side : Cycles σ → Bool) (a : ℕ) : Record side a ≃ Fixed σ :=
  (Equiv.ofBijective edgeBits ⟨edgeBits_injective,edgeBits_surjective⟩).trans
    (fixedGraphEquiv σ).symm

theorem orbit_bits (R : Record side a) :
    orbitBits (realize side a R) = edgeBits R :=
  (fixedGraphEquiv σ).apply_symm_apply _

end GraphCounting.Wilf.Insertion.Strip
