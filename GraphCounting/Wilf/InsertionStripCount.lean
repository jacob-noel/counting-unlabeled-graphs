module

public import GraphCounting.Wilf.InsertionStripProduct

/-! # Counting pattern completions at a prefix

For the count in §11.4 a star appears only once. Fix a representative
row and subtract the other singleton placements in each column factor.
The full-cost polynomial then counts the prefix completions by cost.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {A : Type} [CommRing A]

/-- Retain only one placement when a star is an allowed symbol. -/
def countColumn (j : Fin a) (b : Bool) (p : ColumnPrefix a) (w : Fin a → Prop → A) :=
  columnValue b p w - ∑ i : Fin a with i ≠ j,
    if p.accepts none then ∏ r, w r (single b i r) else 0

private def canonical (j : Fin a) (b : Bool) (f : Fin a → Prop) :=
  ∀ i, readMask b f = {i} → i = j

private theorem countColumn_eq (j : Fin a) (b : Bool) (p : ColumnPrefix a) (w : Fin a → Prop → A) :
    countColumn j b p w = ∑ f : Fin a → Prop, if p.accepts (symbol (readMask b f)) then
      (if canonical j b f then 1 else 0) * (∏ r, w r (f r)) else 0 := by
  rw [countColumn, sub_eq_iff_eq_add, columnValue_eq,
    ← sum_filter_add_sum_filter_not univ (canonical j b)]
  congr 1
  · rw [sum_filter]
    exact sum_congr rfl fun f _ => by by_cases h : canonical j b f <;> simp [h]
  · symm
    refine sum_bij (fun i _ => single b i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 (h i (mask_single b i))⟩
    · intro i _ k _ e
      simpa only [mask_single,singleton_inj] using congrArg (readMask b) e
    · intro f hf
      have ne := (mem_filter.mp hf).2
      unfold canonical at ne
      push Not at ne
      obtain ⟨i,h,hi⟩ := ne
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,mask_injective b ((mask_single b i).trans h.symm)⟩
    · intro i _
      simp [mask_single, symbol]

private def selectRow (j : Fin a) (v : AllColumns side a) (f : Fin a → Prop) : A :=
  if canonical j v.1.1 f then 1 else 0

private theorem selectRow_product (j : Fin a) (P : Pattern side a) (f : Assignment P) :
    (∏ v : AllColumns side a, selectRow j v ((coordinate side a ⟨P,f⟩).1 v)) =
      if f = (fun _ _ => j) then (1 : A) else 0 := by
  have iff : (∀ v : AllColumns side a, canonical j v.1.1 ((coordinate side a ⟨P,f⟩).1 v)) ↔
      f = (fun _ _ => j) := by
    constructor
    · intro h
      exact funext fun B => funext fun v => h ⟨B,v.val⟩ (f B v)
        ((coordinate_mask _ _).trans (mask_star f B v))
    · rintro rfl ⟨B,v⟩ i eq
      have star : P.1 B v = none := by
        rw [← coordinate_symbol ⟨P,fun _ _ => j⟩ ⟨B,v⟩]
        simp [eq, symbol]
      have e : ({j} : Finset (Fin a)) = {i} :=
        (mask_star (P := P) (fun _ _ => j) B ⟨v,star⟩).symm.trans
          ((coordinate_mask _ _).symm.trans eq)
      exact (singleton_inj.mp e).symm
  simp only [selectRow, prod_boole, mem_univ, true_implies, iff]

def Prefix.countProduct (p : Prefix side a) (j : Fin a) (t : A) :=
  let w (o : PairOrbit σ) (e : Prop) := t^(∑ c, cycleLen c * orbitCharge side c o e)
  (∏ v : AllColumns side a, countColumn j v.1.1 (p.columns v) (fun i => w (cellOrbit (v,i)))) *
    ∏ o : Outside side a, factor (permits (p.outside o)) (w o.val)

theorem Prefix.countProduct_eq (p : Prefix side a) (j : Fin a) (t : A) :
    p.countProduct j t = ∑ P : Pattern side a with p.accepts P, t ^ patternCost P := by
  let w (o : PairOrbit σ) (e : Prop) := t^(∑ c, cycleLen c * orbitCharge side c o e)
  refine Eq.trans ?_ (Eq.trans (p.combine w (selectRow j)) ?_)
  · simp only [countProduct, countColumn_eq, selectRow, w]
    congr 1
    exact prod_congr (by ext; simp) fun _ _ => rfl
  rw [Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  simp only [selectRow_product, ite_mul, one_mul, zero_mul]
  by_cases h : p.accepts P
  · simp only [h, ite_true, sum_ite_eq', mem_univ, w, prod_pow_eq_pow_sum]
    rw [← orbit_bits, orbit_sum, cost_eq]
  · simp [h]

open Polynomial

def Prefix.retained (p : Prefix side a) (k : ℕ) :=
  univ.filter (fun P : Pattern side a => p.accepts P ∧ patternCost P ≤ n*k)

/-- Integer coefficient extraction gives the count used in prefix ranking. -/
theorem Prefix.count_retained (p : Prefix side a) (j : Fin a) (k : ℕ) :
    (∑ i ∈ range (n*k+1), (p.countProduct j (X : Polynomial ℤ)).coeff i) =
      ((p.retained k).card : ℤ) := by
  rw [countProduct_eq, retained, ← filter_filter, card_filter]
  simp only [finsetSum_coeff, coeff_X_pow, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Nat.cast_one]
  rw [sum_comm]
  exact sum_congr rfl fun P _ => by simp

theorem cost_bound (j : Fin a) (P : Pattern side a) : patternCost P ≤ n*(n-1) := by
  let f : Assignment P := fun _ _ => j
  rw [← cost_eq P f, Cost.by_cycle (realize side a ⟨P,f⟩).property]
  calc
    _ ≤ ∑ c : Cycles σ, cycleLen c * (n-1) := by
      refine sum_le_sum fun c _ => Nat.mul_le_mul_left _ ?_
      have := Cost.degree_lt (realize side a ⟨P,f⟩).val c
      unfold Cost.charge
      split <;> omega
    _ = _ := by rw [← sum_mul, sum_cycleLen]

theorem Prefix.count_degree (p : Prefix side a) (j : Fin a) :
    (p.countProduct j (X : Polynomial ℤ)).natDegree ≤ n*(n-1) := by
  rw [countProduct_eq]
  exact natDegree_sum_le_of_forall_le _ _ fun P _ =>
    (natDegree_X_pow_le _).trans (cost_bound j P)

/-- Choosing the same row for every star gives an injection into ordinary
edge sets, so even the unrestricted coefficient sum fits in N+1 bits. -/
theorem pattern_bound (j : Fin a) (side : Cycles σ → Bool) :
    Fintype.card (Pattern side a) ≤ 2 ^ n.choose 2 := by
  let edges := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let code (P : Pattern side a) : ↥edges.powerset :=
    ⟨(realize side a ⟨P,fun _ _ => j⟩).val.edgeFinset,
      mem_powerset.mpr (SimpleGraph.edgeFinset_mono le_top)⟩
  have inj : Function.Injective code := by
    intro P Q eq
    have graphs := SimpleGraph.edgeFinset_inj.mp (congrArg Subtype.val eq)
    have h : realize side a ⟨P,fun _ _ => j⟩ = realize side a ⟨Q,fun _ _ => j⟩ :=
      Subtype.ext graphs
    exact (Sigma.mk.inj ((realize side a).injective h)).1
  have le := Fintype.card_le_of_injective code inj
  rwa [Fintype.card_coe, card_powerset, show edges.card = n.choose 2 by
    unfold edges; rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]] at le

end GraphCounting.Wilf.Insertion.Strip
