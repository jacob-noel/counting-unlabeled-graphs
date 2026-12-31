module

public import GraphCounting.Wilf.InsertionStripMarks

/-! # The degree product of a complete pattern

Only a row can receive a variable contribution. At every row the
number of marks is a fixed number plus the occupancy of that row.
Converting marks back to degrees handles the two signs at once.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset Cost
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
  {A : Type} [CommSemiring A]

/-- Degree with u singleton assignments to the given cycle. -/
def degreeAt (P : Pattern side a) (c : Cycles σ) (u : ℕ) :=
  charge n (side c) (baseMarks P c + u)

theorem degreeAt_eq (P : Pattern side a) (c : Cycles σ) (u : ℕ) :
    degreeAt P c u =
      if side c then degreeAt P c 0 - u else degreeAt P c 0 + u := by
  cases e : side c <;> simp [degreeAt, charge, e, Nat.sub_sub, add_assoc]

theorem degree_split (P : Pattern side a) (f : Assignment P) (c : Cycles σ) :
    cycleDegree (realize side a ⟨P,f⟩).val c =
      degreeAt P c (∑ B, ∑ v : Stars P B, if row B (f B v) = c then 1 else 0) := by
  rw [degreeAt, ← charge_split]
  have := degree_lt (realize side a ⟨P,f⟩).val c
  cases side c <;> simp [charge]
  omega

/-- The degree at row i depends only on that strip's assignment. -/
theorem degree_row (P : Pattern side a) (f : Assignment P) (B : Block side a) (i : Fin a) :
    cycleDegree (realize side a ⟨P,f⟩).val (row B i) =
      degreeAt P (row B i) (hits (f B) i) := by
  rw [degree_split, sum_eq_single_of_mem B (mem_univ _)]
  · have same (v : Stars P B) : row B (f B v) = row B i ↔ f B v = i :=
      ⟨fun h => congrArg Prod.snd (inject_row (a₁ := (B,f B v)) (a₂ := (B,i)) h),
        fun h => congrArg (row B) h⟩
    simp [same, hits]
  · intro D _ ne
    refine sum_eq_zero fun v _ => ite_eq_right fun h => ne ?_
    exact congrArg Prod.fst (inject_row (a₁ := (D,f D v)) (a₂ := (B,i)) h)

abbrev Other (side : Cycles σ → Bool) (a : ℕ) :=
  {c : Cycles σ // c ∉ Set.range (fun p : Block side a × Fin a => row p.1 p.2)}

theorem degree_other (P : Pattern side a) (f : Assignment P) (c : Other side a) :
    cycleDegree (realize side a ⟨P,f⟩).val c.val = degreeAt P c.val 0 := by
  rw [degree_split]
  congr 1
  exact sum_eq_zero fun B _ => sum_eq_zero fun v _ =>
    ite_eq_right fun h => c.property ⟨(B,f B v),h⟩

def cycles (side : Cycles σ → Bool) (a : ℕ) :
    (Block side a × Fin a) ⊕ Other side a ≃ Cycles σ :=
  (Equiv.sumCongr (Equiv.ofInjective _ inject_row) (Equiv.refl _)).trans (Equiv.sumCompl _)

def rowWeight (P : Pattern side a) (g : Cycles σ → ℕ → A) (B : Block side a) (i : Fin a) (j : ℕ) :=
  g (row B i) (degreeAt P (row B i) j)

def fixedWeight (P : Pattern side a) (g : Cycles σ → ℕ → A) :=
  ∏ c : Other side a, g c.val (degreeAt P c.val 0)

def value (P : Pattern side a) (g : Cycles σ → ℕ → A) :=
  ∑ f : Assignment P, ∏ c, g c (cycleDegree (realize side a ⟨P,f⟩).val c)

theorem separate (P : Pattern side a) (g : Cycles σ → ℕ → A) (f : Assignment P) :
    (∏ c, g c (cycleDegree (realize side a ⟨P,f⟩).val c)) =
      (∏ B, ∏ i, rowWeight P g B i (hits (f B) i)) * fixedWeight P g := by
  rw [← Equiv.prod_comp (cycles side a), Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · refine prod_congr rfl fun B _ => prod_congr rfl fun i _ => ?_
    exact congrArg (g (row B i)) (degree_row P f B i)
  · exact prod_congr rfl fun c _ => congrArg (g c.val) (degree_other P f c)

/-- Independent strip tables, evaluated up to the actual number of stars. -/
def evaluate (P : Pattern side a) (g : Cycles σ → ℕ → A) :=
  (∏ B, rowTable (Fintype.card (Stars P B)) a (rowWeight P g B)
    (Fin.last (Fintype.card (Stars P B)))) * fixedWeight P g

/-- The product of the tables is exactly V_P(g), for arbitrary tests g. -/
theorem value_eq (P : Pattern side a) (g : Cycles σ → ℕ → A) : value P g = evaluate P g := by
  unfold evaluate value
  simp_rw [rowTable_eq, Fin.val_last, ← table_sum, separate]
  rw [← sum_mul]
  congr 1
  refine Eq.trans ?_ (Eq.trans (Fintype.prod_sum (fun B (f : Stars P B → Fin a) =>
    ∏ i, rowWeight P g B i (hits f i))).symm ?_)
  · exact sum_congr (by ext; simp) fun _ _ => rfl
  · exact prod_congr rfl fun _ _ => sum_congr (by ext; simp) fun _ _ => rfl

theorem assignment_bound (P : Pattern side a) : Nat.card (Assignment P) ≤ 2 ^ n.choose 2 := by
  let edges := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let code (f : Assignment P) : ↥edges.powerset :=
    ⟨(realize side a ⟨P,f⟩).val.edgeFinset, mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩
  have inj : Function.Injective code := by
    intro f g eq
    have graphs := SimpleGraph.edgeFinset_inj.mp (congrArg Subtype.val eq)
    have h : realize side a ⟨P,f⟩ = realize side a ⟨P,g⟩ := Subtype.ext graphs
    exact eq_of_heq (Sigma.mk.inj ((realize side a).injective h)).2
  have le := Nat.card_le_card_of_injective code inj
  rwa [Nat.card_eq_fintype_card (α := ↥edges.powerset), Fintype.card_coe, card_powerset, show
    edges.card = n.choose 2 by unfold edges; rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]] at le

def indicator (side : Cycles σ → Bool) (S : Finset ℕ) (c : Cycles σ) (d : ℕ) :=
  if d ∈ sideSet n S (side c) then 1 else 0

theorem value_test (P : Pattern side a) (S : Finset ℕ) :
    evaluate P (indicator side S) =
      Nat.card {f : Assignment P // ∀ c,
        cycleDegree (realize side a ⟨P,f⟩).val c ∈ sideSet n S (side c)} := by
  rw [← value_eq, value, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones,
    sum_filter]
  exact sum_congr rfl fun f _ => by simp [indicator, prod_boole]

theorem value_bound (P : Pattern side a) (S : Finset ℕ) :
    evaluate P (indicator side S) ≤ 2 ^ n.choose 2 := by
  rw [value_test]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (assignment_bound P)

end GraphCounting.Wilf.Insertion.Strip
