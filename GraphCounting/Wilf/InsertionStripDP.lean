module

public import GraphCounting.Wilf.InsertionCost

/-! # Assigning the stars of one strip

A strip has a finite set of named singleton columns. Removing the
last row partitions its assignments by the subset sent to that row.
Only the size of the remaining set enters the next table.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a : ℕ} {ι : Type} [Fintype ι] {A : Type} [CommSemiring A]

/-- Row counts for a choice of one receiving row per star. -/
def hits (f : ι → Fin a) (i : Fin a) := #{j | f j = i}

private def extend (p : Σ s : Finset ι, ({j // j ∉ s} → Fin a)) (j : ι) : Fin (a+1) :=
  if h : j ∈ p.1 then Fin.last a else (p.2 ⟨j,h⟩).castSucc

omit [Fintype ι] in
private theorem sent_last (s : Finset ι) (f : {j // j ∉ s} → Fin a) (j : ι) :
    extend ⟨s,f⟩ j = Fin.last a ↔ j ∈ s := by
  by_cases h : j ∈ s <;> simp [extend, h]

/-- Deleting the last row remembers exactly its assigned set. -/
private def splitLast (a : ℕ) (ι : Type) [Fintype ι] :
    (Σ s : Finset ι, ({j // j ∉ s} → Fin a)) ≃ (ι → Fin (a+1)) :=
  Equiv.ofBijective extend (by
    constructor
    · rintro ⟨s,f⟩ ⟨t,g⟩ eq
      have e : s = t := by
        ext j
        rw [← sent_last s f, ← sent_last t g, eq]
      subst t
      congr 1
      funext j
      apply Fin.castSucc_injective
      simpa [extend, j.property] using congrFun eq j.val
    · intro f
      let s := univ.filter (fun j => f j = Fin.last a)
      have ne (j : {j // j ∉ s}) : f j.val ≠ Fin.last a := by simpa [s] using j.property
      refine ⟨⟨s, fun j => (f j.val).castPred (ne j)⟩, ?_⟩
      funext j
      by_cases h : j ∈ s
      · exact ((sent_last _ _ _).mpr h).trans (mem_filter.mp h).2.symm
      · simp [extend, h])

private theorem extend_hits (s : Finset ι) (f : {j // j ∉ s} → Fin a) (i : Fin a) :
    hits (extend ⟨s,f⟩) i.castSucc = hits f i := by
  unfold hits
  symm
  apply card_bij (fun j _ => j.val)
  · intro j hj
    simp [extend, j.property, (mem_filter.mp hj).2]
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro j hj
    have ne : j ∉ s := by
      intro h
      exact i.castSucc_ne_last ((mem_filter.mp hj).2.symm.trans ((sent_last s f j).mpr h))
    refine ⟨⟨j,ne⟩, ?_, rfl⟩
    simpa [extend, ne] using hj

private theorem sum_card (f : ℕ → A) (ι : Type) [Fintype ι] :
    ∑ s : Finset ι, f s.card =
      ∑ j ∈ range (Fintype.card ι + 1), (Nat.choose (Fintype.card ι) j : A) * f j := by
  have bound (s : Finset ι) (_ : s ∈ univ) : s.card ∈ range (Fintype.card ι + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s))
  rw [← sum_fiberwise_of_maps_to bound]
  refine sum_congr rfl fun j _ => ?_
  have eq : univ.filter (fun s : Finset ι => s.card = j) = powersetCard j univ := by
    ext s
    simp
  trans ∑ _s ∈ powersetCard j (univ : Finset ι), f j
  · rw [eq]
    exact sum_congr rfl fun s hs => congrArg f (mem_powersetCard.mp hs).2
  · rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- The table D of §11.2. The row function already incorporates the base
degree and the direction in which the assignments change it. -/
def table : (a : ℕ) → (Fin a → ℕ → A) → ℕ → A
  | 0, _, r => if r = 0 then 1 else 0
  | a+1, w, r =>
    ∑ j ∈ range (r+1), (Nat.choose r j : A) * (w (Fin.last a) j *
      table a (fun i => w i.castSucc) (r-j))

theorem table_sum (a : ℕ) (w : Fin a → ℕ → A) (ι : Type) [Fintype ι] :
    ∑ f : ι → Fin a, ∏ i, w i (hits f i) = table a w (Fintype.card ι) := by
  induction a generalizing ι with
  | zero =>
    simp only [table, Fin.prod_univ_zero, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    by_cases h : Fintype.card ι = 0
    · simp [h]
    · simp [h, zero_pow h]
  | succ a ih =>
    rw [← Equiv.sum_comp (splitLast a ι), Fintype.sum_sigma, table, ← sum_card
      (fun j => w (Fin.last a) j * table a (fun i => w i.castSucc) (Fintype.card ι-j)) ι]
    refine sum_congr rfl fun s _ => ?_
    have count : Fintype.card {j // j ∉ s} = Fintype.card ι - s.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [← count, ← ih, mul_sum]
    refine sum_congr (by ext; simp) fun f _ => ?_
    have last : hits (extend ⟨s,f⟩) (Fin.last a) = s.card := by simp [hits, sent_last]
    rw [Fin.prod_univ_castSucc, mul_comm]
    rw [show splitLast a ι ⟨s,f⟩ = extend ⟨s,f⟩ from rfl, last]
    congr 1
    exact prod_congr rfl fun i _ => congrArg (w i.castSucc) (extend_hits s f i)

/-- In a bottom-up evaluation each prior row is shared by all entries
of the next row. Each entry uses at most l+1 summands. -/
def rowTable (l : ℕ) : (a : ℕ) → (Fin a → ℕ → A) → Fin (l+1) → A
  | 0, _ => fun r => if r.val = 0 then 1 else 0
  | a+1, w =>
    let prior := rowTable l a (fun i => w i.castSucc)
    fun r => ∑ j ∈ range (r.val+1), (Nat.choose r.val j : A) *
      (w (Fin.last a) j * prior ⟨r.val-j, by omega⟩)

theorem rowTable_eq (l a : ℕ) (w : Fin a → ℕ → A) (r : Fin (l+1)) :
    rowTable l a w r = table a w r.val := by
  induction a generalizing r with
  | zero => rfl
  | succ a ih =>
    rw [rowTable, table]
    exact sum_congr rfl fun j _ => by rw [ih]

/-- The integer table for indicator weights counts passing assignments. -/
theorem table_test (a : ℕ) (pass : Fin a → ℕ → Prop) (ι : Type) [Fintype ι] :
    table a (fun i j => if pass i j then 1 else 0) (Fintype.card ι) =
      Nat.card {f : ι → Fin a // ∀ i, pass i (hits f i)} := by
  rw [← table_sum _ _ ι, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_ones,
    sum_filter]
  refine sum_congr rfl fun f _ => ?_
  by_cases p : ∀ i, pass i (hits f i)
  · simp [p]
  · rw [ite_eq_right p]
    push Not at p
    obtain ⟨i,hi⟩ := p
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem table_bound (a : ℕ) (pass : Fin a → ℕ → Prop) (l : ℕ) :
    table a (fun i j => if pass i j then 1 else 0) l ≤ a^l := by
  have h := table_test a pass (Fin l)
  rw [Fintype.card_fin] at h
  rw [h]
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
    Nat.card_le_card_of_injective
      (@Subtype.val (Fin l → Fin a) (fun f => ∀ i, pass i (hits f i))) Subtype.val_injective

end GraphCounting.Wilf.Insertion.Strip
