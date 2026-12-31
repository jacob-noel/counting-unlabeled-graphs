module

public import GraphCounting.Wilf.DegreeReflectionInjection
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin

/-! # Cyclic distribution of the prescribed edges, §12.1

A row receives the next q labels of the T middle vertices. The last
vertex continues at the same cursor with its own length e.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout

open Finset

variable {T s q k e : ℕ}

def marked (start q : ℕ) (i : Fin T) := ∃ j : Fin q, (start+j.val) % T = i.val

instance (start q : ℕ) (i : Fin T) : Decidable (marked start q i) := by
  unfold marked
  infer_instance

def entry (start q : ℕ) (i : Fin T) : ℕ := if marked start q i then 1 else 0

def load (m : ℕ) (i : Fin T) := ∑ j ∈ range m, if j % T = i.val then 1 else 0

theorem entry_eq (start : ℕ) (fit : q ≤ T) (i : Fin T) :
    entry start q i = ∑ j ∈ range q, if (start+j) % T = i.val then 1 else 0 := by
  rw [sum_range, entry]
  split
  next h =>
    obtain ⟨j,hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _),ite_eq_left hj]
    intro l _ ne
    apply ite_eq_right
    intro eq
    have same : l.val ≡ j.val [MOD T] :=
      Nat.ModEq.add_left_cancel' start (eq.trans hj.symm)
    exact ne (Fin.ext (same.eq_of_lt_of_lt (l.isLt.trans_le fit) (j.isLt.trans_le fit)))
  next h =>
    exact (sum_eq_zero fun j _ => ite_eq_right (fun eq => h ⟨j,eq⟩)).symm

theorem row_count (start : ℕ) (positive : 0 < T) (fit : q ≤ T) :
    ∑ i : Fin T, entry start q i = q := by
  simp_rw [entry_eq start fit]
  rw [sum_comm]
  have one (j : ℕ) : ∑ i : Fin T, (if (start+j) % T = i.val then 1 else 0) = 1 := by
    let i : Fin T := ⟨(start+j)%T,Nat.mod_lt _ positive⟩
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl]
    exact fun l _ ne => ite_eq_right fun eq => ne (Fin.ext eq.symm)
  simp [one]

theorem load_prefix (i : Fin T) (m : ℕ) (le : m ≤ T) :
    load m i = if i.val < m then 1 else 0 := by
  have plain : load m i = ∑ j ∈ range m, if j = i.val then 1 else 0 :=
    sum_congr rfl fun j hj => by rw [Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le le)]
  simp only [plain,sum_ite_eq',mem_range]

theorem load_cycle (i : Fin T) (m : ℕ) : load (T+m) i = 1 + load m i := by
  have one : load T i = 1 := by rw [load_prefix i T le_rfl,ite_eq_left i.isLt]
  rw [load,sum_range_add]
  exact congrArg₂ (· + ·) one (sum_congr rfl fun j _ => by rw [Nat.add_mod_left])

theorem load_eq (m : ℕ) (i : Fin T) :
    load m i = m/T + if i.val < m%T then 1 else 0 := by
  have cycles (k r : ℕ) (le : r ≤ T) :
      load (T*k+r) i = k + if i.val < r then 1 else 0 := by
    induction k with
    | zero => simp [load_prefix i r le]
    | succ k ih =>
      rw [Nat.mul_succ, add_comm (T*k), add_assoc, load_cycle, ih]
      omega
  have eq := cycles (m/T) (m%T) (Nat.mod_lt m (Nat.zero_lt_of_lt i.isLt)).le
  rw [Nat.div_add_mod] at eq
  exact eq

theorem load_add (m : ℕ) (i : Fin T) (fit : q ≤ T) :
    load (m+q) i = load m i + entry m q i := by
  rw [load,sum_range_add,entry_eq m fit]
  rfl

theorem load_rows (s : ℕ) (i : Fin T) (fit : q ≤ T) :
    load (s*q) i = ∑ j : Fin s, entry (j.val*q) q i := by
  rw [← sum_range (f := fun j => entry (j*q) q i)]
  induction s with
  | zero => simp [load]
  | succ s ih => rw [Nat.succ_mul,load_add _ i fit,ih,sum_range_succ]

theorem supplied (s : ℕ) (i : Fin T) (fit : q ≤ T) (last : e ≤ T) :
    load (s*q+e) i = (∑ j : Fin s, entry (j.val*q) q i) + entry (s*q) e i := by
  rw [load_add _ i last,load_rows s i fit]

theorem total_load (m : ℕ) (pos : 0 < T) : ∑ i : Fin T, load m i = m := by
  induction m with
  | zero => simp [load]
  | succ m ih =>
    simp_rw [load_add m _ (show 1 ≤ T from pos)]
    rw [sum_add_distrib,ih,row_count m pos pos]

def target (k m : ℕ) (i : Fin T) := k - load m i

theorem balanced (k m T : ℕ) : Reflection.Balanced (target (T := T) k m) := by
  intro i j
  rw [target,target,load_eq,load_eq]
  split_ifs <;> omega

theorem load_cap (m : ℕ) (i : Fin T) (fit : m ≤ T*k) : load m i ≤ k := by
  have over : T*(m/T) + m%T = m := Nat.div_add_mod _ _
  have bound : m/T ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt i.isLt)
    omega
  rw [load_eq]
  split
  case isFalse => omega
  have : m/T ≠ k := by intro h; rw [h] at over; omega
  omega

theorem target_total (m : ℕ) (pos : 0 < T) (fit : m ≤ T*k) :
    (∑ i : Fin T, target k m i) + m = T*k := by
  conv_lhs => rhs; rw [← total_load m pos]
  rw [← sum_add_distrib]
  simp only [target,Nat.sub_add_cancel (load_cap m _ fit),sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]

end GraphCounting.Wilf.Degrees.Layout
