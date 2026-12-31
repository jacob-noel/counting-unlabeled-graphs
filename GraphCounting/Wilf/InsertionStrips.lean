module

public import GraphCounting.Wilf.InsertionStripDP

/-! # The strips of §11.2

Each side is ordered separately by label, with the low side first.
Only full blocks supply rows. All later fixed points, including any in
short blocks, supply columns. Every cell has a distinct pair orbit.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical
variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

/-- Fixed points on one side, in their ordinary order. -/
def points (side : Cycles σ → Bool) (b : Bool) :=
  univ.filter (fun v => σ v = v ∧ side (classOf σ v) = b)

abbrev Block (side : Cycles σ → Bool) (a : ℕ) :=
  Σ b : Bool, Fin ((points side b).card / a)

def position (B : Block side a) (i : Fin a) : Fin (points side B.1).card :=
  ⟨a*B.2.val + i.val, by
    have hi := i.isLt
    have le := (Nat.le_div_iff_mul_le (show 0 < a by omega)).mp B.2.isLt
    rw [Nat.succ_mul, Nat.mul_comm B.2.val] at le
    omega⟩

def vertex (B : Block side a) (i : Fin a) :=
  (points side B.1).orderEmbOfFin rfl (position B i)

def row (B : Block side a) (i : Fin a) := classOf σ (vertex B i)

theorem on_side (B : Block side a) (i : Fin a) :
    σ (vertex B i) = vertex B i ∧ side (row B i) = B.1 :=
  (mem_filter.mp ((points side B.1).orderEmbOfFin_mem rfl (position B i))).2

private theorem inject_vertex : Function.Injective
    (fun p : Block side a × Fin a => vertex p.1 p.2) := by
  rintro ⟨⟨b,x⟩,i⟩ ⟨⟨c,y⟩,j⟩ eq
  change vertex ⟨b,x⟩ i = vertex ⟨c,y⟩ j at eq
  have e : b = c := ((on_side _ i).2.symm.trans
    (congrArg (side ∘ classOf σ) eq)).trans (on_side _ j).2
  subst c
  have h : a*x.val+i.val = a*y.val+j.val :=
    congrArg Fin.val (((points side b).orderEmbOfFin rfl).injective eq)
  have pos : 0 < a := Nat.zero_lt_of_lt i.isLt
  have ex := congrArg (· / a) h
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt i.isLt, Nat.div_eq_of_lt j.isLt,
    add_zero] at ex
  cases Fin.ext ex
  cases Fin.ext (Nat.add_left_cancel h)
  rfl

/-- Columns are precisely the fixed points which follow the entire block. -/
abbrev Column (B : Block side a) :=
  {v : Fin n // σ v = v ∧ (B.1 < side (classOf σ v) ∨
    B.1 = side (classOf σ v) ∧ ∀ i, vertex B i < v)}

def col (B : Block side a) (v : Column B) := classOf σ v.val

theorem ordered (B : Block side a) (v : Column B) (i : Fin a) :
    side (row B i) < side (col B v) ∨
    side (row B i) = side (col B v) ∧ vertex B i < v.val := by
  rw [(on_side B i).2]
  exact v.property.2.imp_right fun h => ⟨h.1,h.2 i⟩

theorem cells_ne (B : Block side a) (v : Column B) (i : Fin a) : vertex B i ≠ v.val := by
  intro e
  simpa [row, col, e] using ordered B v i

private theorem fixed_pow {v : Fin n} (h : σ v = v) (k : ℕ) : (σ^k) v = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, h, ih]

theorem fixed_class {v w : Fin n} (h : σ v = v) (eq : classOf σ v = classOf σ w) : v = w := by
  obtain ⟨k,_,e⟩ := (show σ.SameCycle v w from Quotient.exact eq).exists_pow_eq'
  exact (fixed_pow h k).symm.trans e

theorem fixed_length {v : Fin n} (h : σ v = v) : cycleLen (classOf σ v) = 1 := by
  have eq : vertices (classOf σ v) = {v} := by
    ext w
    simp only [mem_vertices, mem_singleton]
    exact ⟨fun e => (fixed_class h e.symm).symm, fun e => congrArg _ e⟩
  rw [cycleLen, eq, card_singleton]

theorem inject_row : Function.Injective (fun p : Block side a × Fin a => row p.1 p.2) :=
  fun p _ eq => inject_vertex (fixed_class (on_side p.1 p.2).1 eq)

abbrev Cell (side : Cycles σ → Bool) (a : ℕ) := (Σ B : Block side a, Column B) × Fin a

def cellOrbit (p : Cell side a) : PairOrbit σ :=
  pairClass σ _ _ (cells_ne p.1.1 p.1.2 p.2)

theorem cell_injective : Function.Injective (cellOrbit (side := side) (a := a)) := by
  rintro ⟨⟨B,v⟩,i⟩ ⟨⟨D,w⟩,j⟩ eq
  obtain ⟨k,h⟩ := (pairClass_eq_iff (cells_ne B v i) (cells_ne D w j)).mp eq
  rw [fixed_pow (on_side B i).1, fixed_pow v.property.1] at h
  rcases h with ⟨he,hv⟩ | ⟨he,hv⟩
  · have hrow : (B,i) = (D,j) := inject_vertex he
    cases hrow
    cases Subtype.ext hv
    rfl
  · have p := ordered B v i
    have q := ordered D w j
    unfold row col at p q
    rw [he,hv] at p
    rcases p with p | ⟨p,hp⟩ <;> rcases q with q | ⟨q,hq⟩
    · exact (lt_asymm p q).elim
    · exact (p.ne q.symm).elim
    · exact (q.ne p.symm).elim
    · exact (lt_asymm hp hq).elim

abbrev Outside (side : Cycles σ → Bool) (a : ℕ) :=
  {o : PairOrbit σ // o ∉ Set.range (cellOrbit (side := side) (a := a))}

/-- This decomposition keeps one bit per orbit outside the strips. -/
def positions (side : Cycles σ → Bool) (a : ℕ) :
    Cell side a ⊕ Outside side a ≃ PairOrbit σ :=
  (Equiv.sumCongr (Equiv.ofInjective cellOrbit cell_injective) (Equiv.refl _)).trans
    (Equiv.sumCompl _)

theorem sum_positions {M : Type} [AddCommMonoid M] [Fintype (PairOrbit σ)]
    (side : Cycles σ → Bool) (a : ℕ) (w : PairOrbit σ → M) :
    (∑ o, w o) = (∑ B : Block side a, ∑ v : Column B, ∑ i : Fin a,
      w (cellOrbit (side := side) (a := a) (⟨B,v⟩,i))) +
      ∑ o : Outside side a, w o.val := by
  rw [← Equiv.sum_comp (positions side a), Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  rfl

end GraphCounting.Wilf.Insertion.Strip
