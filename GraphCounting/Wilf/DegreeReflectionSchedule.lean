module

public import GraphCounting.Wilf.DegreeReflectionVisit

/-! # The degree schedule in Lemma 12.1

The least surplus and least deficit, and the number of units moved,
depend only on the degree vector. A step resolves at least one unequal
coordinate permanently. Equality of the sums rules out a single
remaining unequal coordinate.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reflection

open Finset

abbrev Profile (n : ℕ) := Fin n → ℕ
abbrev Move := ℕ × ℕ × ℕ

variable {n : ℕ}

def Balanced (b : Profile n) : Prop := ∀ i j, b i ≤ b j + 1

def value (d : Profile n) (i : ℕ) := if h : i < n then d ⟨i,h⟩ else 0

theorem value_eq (d : Profile n) (i : Fin n) : value d i.val = d i :=
  dite_eq_left i.isLt

def surplus (b d : Profile n) := first n (fun i => value b i < value d i)

def move (b d : Profile n) : Move :=
  let u := surplus b d
  let v := surplus d b
  (u,v,min (value d u - value b u) (value b v - value d v))

def update (d : Profile n) (m : Move) (i : Fin n) :=
  if i.val = m.1 then d i - m.2.2 else if i.val = m.2.1 then d i + m.2.2 else d i

def next (b d : Profile n) := update d (move b d)

def unresolved (b d : Profile n) := univ.filter fun i => d i ≠ b i

variable {b d : Profile n}

structure Counts (b d : Profile n) (u v : Fin n) (c : ℕ) : Prop where
  plus : b u < d u
  minus : d v < b v
  amount : c = min (d u - b u) (b v - d v)

theorem surplus_exists (mass : ∑ i, d i = ∑ i, b i) (ne : d ≠ b) :
    ∃ u : Fin n, surplus b d = u.val ∧ b u < d u := by
  have exists_gt : ∃ u, b u < d u := by
    by_contra! small
    have strict : ∃ i ∈ (univ : Finset (Fin n)), d i < b i := by
      by_contra! h
      exact ne (funext fun i => le_antisymm (small i) (h i (mem_univ _)))
    exact (sum_lt_sum (fun i _ => small i) strict).ne mass
  obtain ⟨i,hi⟩ := exists_gt
  have p : value b i.val < value d i.val := by simpa only [value_eq] using hi
  have spec := first_spec (n := n) (p := fun j => value b j < value d j) ⟨_,i.isLt,p⟩
  let u : Fin n := ⟨surplus b d,spec.1⟩
  exact ⟨u,rfl,by rw [← value_eq b u,← value_eq d u]; exact spec.2.1⟩

theorem move_exists (mass : ∑ i, d i = ∑ i, b i) (ne : d ≠ b) :
    ∃ (u v : Fin n) (c : ℕ), move b d = (u.val,v.val,c) ∧ Counts b d u v c := by
  obtain ⟨u,hu,gu⟩ := surplus_exists mass ne
  obtain ⟨v,hv,gv⟩ := surplus_exists mass.symm ne.symm
  unfold move
  rw [hu,hv]
  dsimp only
  simp only [value_eq]
  exact ⟨u,v,_,rfl,gu,gv,rfl⟩

theorem move_idle (b : Profile n) : move b b = (n,n,0) := by
  have idle : surplus b b = n := by simp [surplus,first,List.getD_eq_getElem?_getD]
  simp [move,idle]

theorem next_idle (b : Profile n) : next b b = b := by
  rw [next, move_idle]
  funext i
  simp [update]

namespace Counts

variable {u v : Fin n} {c : ℕ} (h : Counts b d u v c)
include h

theorem distinct : u ≠ v := by
  rintro rfl
  exact (lt_asymm h.plus h.minus)

theorem positive : 0 < c := by
  rw [h.amount]
  exact lt_min (Nat.sub_pos_of_lt h.plus) (Nat.sub_pos_of_lt h.minus)

theorem gap (balanced : Balanced b) : (c : ℤ) ≤ (d u : ℤ) - d v := by
  have := balanced v u
  obtain ⟨plus,minus,amount⟩ := h
  omega

theorem update_sum :
    ∑ i, update d (u.val,v.val,c) i = ∑ i, d i := by
  have term (i : Fin n) :
      update d (u.val,v.val,c) i + (if i = u then c else 0) =
        d i + (if i = v then c else 0) := by
    by_cases hu : i = u
    · subst i
      simp only [update,h.distinct,Fin.val_inj,ite_true,ite_false,add_zero]
      have := h.amount
      omega
    simp [update,Fin.val_inj,hu,add_ite]
  have sum := sum_congr (s₁ := univ) rfl fun i _ => term i
  simp only [sum_add_distrib,Fintype.sum_ite_eq'] at sum
  exact Nat.add_right_cancel sum

theorem decreases :
    (unresolved b (update d (u.val,v.val,c))).card < (unresolved b d).card := by
  apply card_lt_card
  have old_u : u ∈ unresolved b d := mem_filter.mpr ⟨mem_univ _,h.plus.ne'⟩
  have old_v : v ∈ unresolved b d := mem_filter.mpr ⟨mem_univ _,h.minus.ne⟩
  constructor
  · intro i hi
    by_cases hu : i = u
    · exact hu.symm ▸ old_u
    by_cases hv : i = v
    · exact hv.symm ▸ old_v
    simpa [unresolved,update,Fin.val_inj,hu,hv] using hi
  · intro subset
    have hu := (mem_filter.mp (subset old_u)).2
    have hv := (mem_filter.mp (subset old_v)).2
    simp only [update,Fin.val_inj,h.distinct.symm,ite_true,ite_false] at hu hv
    obtain ⟨plus,minus,amount⟩ := h
    omega

end Counts

theorem next_sum (mass : ∑ i, d i = ∑ i, b i) : ∑ i, next b d i = ∑ i, b i := by
  by_cases eq : d = b
  · rw [eq,next_idle]
  obtain ⟨u,v,c,step,ok⟩ := move_exists mass eq
  rw [next,step,ok.update_sum,mass]

theorem schedule_mass (mass : ∑ i, d i = ∑ i, b i) (k : ℕ) :
    ∑ i, (next b)^[k] d i = ∑ i, b i := by
  induction k with
  | zero => exact mass
  | succ k ih => rw [Function.iterate_succ_apply']; exact next_sum ih

theorem schedule_bound (mass : ∑ i, d i = ∑ i, b i) (k : ℕ) :
    (unresolved b ((next b)^[k] d)).card ≤ n - k := by
  induction k with
  | zero => simpa using card_le_univ (unresolved b d)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases done : (next b)^[k] d = b
    · rw [done,next_idle]; simp [unresolved]
    obtain ⟨u,v,c,step,ok⟩ := move_exists (schedule_mass mass k) done
    rw [next,step]
    have := ok.decreases
    omega

/-- T−1 transfers suffice, with idle steps if balance is reached earlier. -/
theorem schedule_done (mass : ∑ i, d i = ∑ i, b i) : (next b)^[n-1] d = b := by
  by_contra ne
  obtain ⟨u,v,c,step,ok⟩ := move_exists (schedule_mass mass (n-1)) ne
  have hu : u ∈ unresolved b ((next b)^[n-1] d) := mem_filter.mpr ⟨mem_univ _,ok.plus.ne'⟩
  have hv : v ∈ unresolved b ((next b)^[n-1] d) := mem_filter.mpr ⟨mem_univ _,ok.minus.ne⟩
  have count := one_lt_card.mpr ⟨u,hu,v,hv,ok.distinct⟩
  have := schedule_bound mass (n-1)
  omega

end GraphCounting.Wilf.Degrees.Reflection
