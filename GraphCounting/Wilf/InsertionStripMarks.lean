module

public import GraphCounting.Wilf.InsertionStripPatterns

/-! # The two ends of a strip column

An orbit contributes its degree to the mark count at a cycle exactly
when its presence bit agrees with the test at that cycle. In a strip,
the row reads the mask. The column reads that same mask or its complement.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Cost
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

/-- Number of marks supplied to a vertex of cycle c by a single orbit. -/
def orbitCharge (side : Cycles σ → Bool) (c : Cycles σ) (o : PairOrbit σ) (edge : Prop) :=
  if edge ↔ side c = false then cycleDegree (orbitGraph o) c else 0

theorem charge_by_orbit [Fintype (PairOrbit σ)] (side : Cycles σ → Bool)
    (G : Fixed σ) (c : Cycles σ) :
    charge n (side c) (cycleDegree G.val c) =
      ∑ o, orbitCharge side c o (orbitBits G o) := by
  cases h : side c with
  | false => simpa [charge, orbitCharge, h] using degree_by_orbit G c
  | true =>
    have fix : Fixes σ G.valᶜ := by
      intro i j
      simp only [SimpleGraph.compl_adj, ne_eq, σ.injective.eq_iff, G.property i j]
    have bits (o : PairOrbit σ) : orbitBits ⟨_,fix⟩ o ↔ ¬orbitBits G o := by
      refine Quotient.inductionOn o ?_
      rintro ⟨⟨i,j⟩,ne⟩
      change G.valᶜ.Adj i j ↔ ¬G.val.Adj i j
      simp [SimpleGraph.compl_adj, show i ≠ j from ne]
    have eq := degree_by_orbit ⟨_,fix⟩ c
    rw [degree_at fix (classOf_out σ c), SimpleGraph.degree_compl, Fintype.card_fin,
      ← degree_at G.property (classOf_out σ c)] at eq
    simpa only [charge, orbitCharge, h, Bool.true_eq_false, iff_false, bits, ite_true,
      Bool.false_eq_true, ite_false] using eq

private theorem cell_degree (B : Block side a) (v : Column B) (i : Fin a) (c : Cycles σ) :
    cycleDegree (orbitGraph (cellOrbit (⟨B,v⟩,i))) c =
      (if row B i = c then 1 else 0) + (if col B v = c then 1 else 0) := by
  have ne : row B i ≠ col B v := fun e =>
    cells_ne B v i (fixed_class (on_side B i).1 e)
  have r : cycleLen (row B i) = 1 := fixed_length (on_side B i).1
  have s : cycleLen (col B v) = 1 := fixed_length v.property.1
  unfold cellOrbit
  by_cases hr : row B i = c
  · subst c
    rw [between_degree (cells_ne B v i) (c := row B i) (d := col B v) rfl rfl ne]
    simp [r, s, Ne.symm ne]
  by_cases hc : col B v = c
  · subst c
    rw [pairClass_swap σ _ _ (cells_ne B v i), between_degree _ (c := col B v)
      (d := row B i) rfl rfl (Ne.symm ne)]
    simp [r, s, ne]
  rw [away_degree _ c hr hc, ite_eq_right hr, ite_eq_right hc]

/-- The marks at the column vertex. -/
def atColumn (B : Block side a) (v : Column B) (m : Finset (Fin a)) :=
  if B.1 = side (col B v) then m else mᶜ

theorem cell_charge (R : Record side a) (B : Block side a) (v : Column B)
    (i : Fin a) (c : Cycles σ) :
    orbitCharge side c (cellOrbit (⟨B,v⟩,i)) (edgeBits R (cellOrbit (⟨B,v⟩,i))) =
      (if i ∈ mask R.1 R.2 B v then (if row B i = c then 1 else 0) else 0) +
      (if i ∈ atColumn B v (mask R.1 R.2 B v) then (if col B v = c then 1 else 0) else 0) := by
  rw [orbitCharge, cell_degree, propext (bits_cell R B v i)]
  have ne : row B i ≠ col B v := fun e =>
    cells_ne B v i (fixed_class (on_side B i).1 e)
  by_cases hr : row B i = c
  · subst c
    simp only [(on_side B i).2]
    cases h : B.1 <;> simp [Ne.symm ne]
  by_cases hc : col B v = c
  · subst c
    unfold atColumn
    cases h : B.1 <;> cases k : side (col B v) <;> simp [ne]
  simp [hr,hc]

theorem column_charge (R : Record side a) (B : Block side a) (v : Column B)
    (c : Cycles σ) :
    (∑ i : Fin a, orbitCharge side c (cellOrbit (⟨B,v⟩,i))
      (edgeBits R (cellOrbit (⟨B,v⟩,i)))) =
      (∑ i ∈ mask R.1 R.2 B v, if row B i = c then 1 else 0) +
      (if col B v = c then (atColumn B v (mask R.1 R.2 B v)).card else 0) := by
  simp only [cell_charge, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  by_cases h : col B v = c <;> simp [h]

/-- A star contributes no marks to the row constants and one mark
(or a−1 in a mixed column) to the column constant. -/
def background (P : Pattern side a) (B : Block side a) (v : Column B) (c : Cycles σ) :=
  match P.1 B v with
  | none => if col B v = c then (if B.1 = side (col B v) then 1 else a-1) else 0
  | some m => (∑ i ∈ m.val, if row B i = c then 1 else 0) +
      if col B v = c then (atColumn B v m.val).card else 0

theorem strip_charge (P : Pattern side a) (f : Assignment P) (B : Block side a)
    (c : Cycles σ) :
    (∑ v : Column B, ∑ i : Fin a, orbitCharge side c (cellOrbit (⟨B,v⟩,i))
      (edgeBits ⟨P,f⟩ (cellOrbit (⟨B,v⟩,i)))) =
      (∑ v : Column B, background P B v c) +
        ∑ v : Stars P B, if row B (f B v) = c then 1 else 0 := by
  let extra (v : Column B) := if e : P.1 B v = none then
    (if row B (f B ⟨v,e⟩) = c then 1 else 0) else 0
  have sum : (∑ v : Stars P B, if row B (f B v) = c then 1 else 0) =
      ∑ v : Column B, extra v := by
    rw [← sum_filter_of_ne (p := fun v => P.1 B v = none)
      (f := extra) (by intro v _ hv; by_contra h; simp [extra,h] at hv)]
    rw [sum_subtype _ (p := fun v => P.1 B v = none) (by simp) extra]
    exact sum_congr rfl fun v _ => by simp [extra, v.property]
  rw [sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [column_charge]
  cases e : P.1 B v with
  | none =>
    have eq : mask P f B v = {f B ⟨v,e⟩} := mask_star f B ⟨v,e⟩
    simp only [eq, background, extra, e, dite_true, sum_singleton]
    by_cases h : B.1 = side (col B v) <;>
      simp [atColumn, h, card_compl, add_comm]
  | some m =>
    simp [background, extra, e, mask_full f B e]

/-- Mark count before assigning stars to their rows. -/
def baseMarks (P : Pattern side a) (c : Cycles σ) :=
  (∑ B : Block side a, ∑ v : Column B, background P B v c) +
    ∑ o : Outside side a, orbitCharge side c o.val (P.2 o)

theorem charge_split (P : Pattern side a) (f : Assignment P) (c : Cycles σ) :
    charge n (side c) (cycleDegree (realize side a ⟨P,f⟩).val c) =
      baseMarks P c + ∑ B, ∑ v : Stars P B, if row B (f B v) = c then 1 else 0 := by
  let := Fintype.ofFinite (PairOrbit σ)
  rw [charge_by_orbit, orbit_bits, sum_positions side a, baseMarks]
  simp_rw [strip_charge, bits_outside]
  rw [sum_add_distrib, add_right_comm]
  congr 2
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- Each star adds one mark on a one-vertex cycle, independently of its row. -/
def patternCost (P : Pattern side a) :=
  (∑ c, cycleLen c * baseMarks P c) + ∑ B, Fintype.card (Stars P B)

theorem cost_eq (P : Pattern side a) (f : Assignment P) :
    total (realize side a ⟨P,f⟩).val (side ∘ classOf σ) = patternCost P := by
  rw [by_cycle (realize side a ⟨P,f⟩).property]
  simp only [charge_split, mul_add, sum_add_distrib, patternCost, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single_of_mem (row B (f B v)) (mem_univ _)]
  · rw [ite_eq_left rfl, mul_one]
    exact fixed_length (on_side B (f B v)).1
  · intro c _ h
    rw [ite_eq_right (Ne.symm h), mul_zero]

end GraphCounting.Wilf.Insertion.Strip
