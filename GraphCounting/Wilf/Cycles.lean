module

public import GraphCounting.Wilf.PairOrbits
public import Mathlib.Data.Nat.ModEq

/-! Cycles of the vertex permutation, including singleton cycles.
One representative vertex in each cycle fixes its phase. -/

@[expose] public section

namespace GraphCounting.Wilf

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-- The cycles include fixed points. -/
abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid σ)

noncomputable scoped instance cyclesFintype : Fintype (Cycles σ) :=
  Fintype.ofFinite _

/-- Order the cycles by their representative vertices to list each pair once. -/
noncomputable scoped instance cyclesOrder : LinearOrder (Cycles σ) :=
  LinearOrder.lift' Quotient.out Quotient.out_injective

def classOf (i : Fin n) : Cycles σ := Quotient.mk _ i

@[simp] theorem classOf_out (C : Cycles σ) : classOf σ C.out = C :=
  Quotient.out_eq _

@[simp] theorem classOf_apply (i : Fin n) : classOf σ (σ i) = classOf σ i :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl)

@[simp] theorem classOf_pow (i : Fin n) (k : ℕ) : classOf σ ((σ ^ k) i) = classOf σ i :=
  Quotient.sound (Equiv.Perm.sameCycle_pow_left.mpr Equiv.Perm.SameCycle.rfl)

variable {σ}

/-- The sites of one cycle. -/
noncomputable def vertices (C : Cycles σ) : Finset (Fin n) :=
  Finset.univ.filter fun i => classOf σ i = C

@[simp] theorem mem_vertices (C : Cycles σ) (i : Fin n) :
    i ∈ vertices C ↔ classOf σ i = C := by simp [vertices]

@[simp] theorem out_mem_vertices (C : Cycles σ) : C.out ∈ vertices C :=
  (mem_vertices C _).mpr (classOf_out σ C)

/-- A period, measured in vertices. -/
noncomputable def cycleLen (C : Cycles σ) : ℕ := (vertices C).card

theorem cycleLen_pos (C : Cycles σ) : 0 < cycleLen C :=
  Finset.card_pos.mpr ⟨C.out, out_mem_vertices C⟩

theorem isCycleOn_vertices (C : Cycles σ) : σ.IsCycleOn (vertices C) := by
  constructor
  · exact σ.bijOn (fun i => by simp)
  · intro i hi j hj
    exact Quotient.exact (((mem_vertices C i).mp hi).trans ((mem_vertices C j).mp hj).symm)

theorem phase_eq_iff (C : Cycles σ) {a b : ℕ} :
    (σ ^ a) C.out = (σ ^ b) C.out ↔ a ≡ b [MOD cycleLen C] :=
  (isCycleOn_vertices C).pow_apply_eq_pow_apply (out_mem_vertices C)

theorem phase_zero_iff (C : Cycles σ) {a : ℕ} :
    (σ ^ a) C.out = C.out ↔ cycleLen C ∣ a :=
  (isCycleOn_vertices C).pow_apply_eq (out_mem_vertices C)

theorem phase_exists (C : Cycles σ) (x : Fin n) (hx : classOf σ x = C) :
    ∃ a < cycleLen C, (σ ^ a) C.out = x :=
  (isCycleOn_vertices C).exists_pow_eq (out_mem_vertices C) ((mem_vertices C x).mpr hx)

/-- The cycles partition the vertices, with no exception for fixed points. -/
theorem sum_cycleLen (σ : Equiv.Perm (Fin n)) : ∑ C : Cycles σ, cycleLen C = n := by
  simpa [cycleLen, vertices] using! Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Cycles σ)) (classOf σ)

end GraphCounting.Wilf
