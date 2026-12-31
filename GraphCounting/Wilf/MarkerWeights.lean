module

public import GraphCounting.Wilf.Derangements
import Mathlib.Tactic.Ring

/-! # Separating classes by scaling the parts

Multiplication by a marker scales every within-class gcd. For
distinct classes, first cancel the common factor of their two markers,
as in `ClassCellMass`. Disjoint scaled classes then give the product
formula for the centralizer.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset

/-- Cross contribution of two classes of cycles, with multiplicity. -/
def cross (s t : Multiset ℕ) : ℕ := (s.map fun x => gcdSum x t).sum

@[simp] theorem cross_zero_left (t : Multiset ℕ) : cross 0 t = 0 := by simp [cross]

@[simp] theorem cross_zero_right (s : Multiset ℕ) : cross s 0 = 0 := by simp [cross]

@[simp] theorem cross_cons (a : ℕ) (s t : Multiset ℕ) :
    cross (a ::ₘ s) t = gcdSum a t + cross s t := by simp [cross]

theorem cross_add_left (s t u : Multiset ℕ) :
    cross (s + t) u = cross s u + cross t u := by simp [cross]

theorem cross_comm (s t : Multiset ℕ) : cross s t = cross t s := by
  have step (a : ℕ) (u v : Multiset ℕ) : cross u (a ::ₘ v) = gcdSum a u + cross u v := by
    induction u using Multiset.induction_on with
    | empty => simp
    | cons x u ih =>
      rw [cross_cons, gcdSum_cons, ih, gcdSum_cons, cross_cons, Nat.gcd_comm x a]
      omega
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [step, ih, cross_cons]

theorem cross_add_right (s t u : Multiset ℕ) :
    cross s (t + u) = cross s t + cross s u := by
  rw [cross_comm, cross_add_left, cross_comm t, cross_comm u]

theorem G_add (s t : Multiset ℕ) : G (s + t) = G s + G t + cross s t := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have add : gcdSum a (s + t) = gcdSum a s + gcdSum a t := by simp [gcdSum]
    rw [Multiset.cons_add, G_cons, G_cons, add, ih, cross_cons]
    omega

/-- Scale every part by its class marker. -/
def dilate (q : ℕ) (s : Multiset ℕ) : Multiset ℕ := s.map (q * ·)

@[simp] theorem dilate_zero (q : ℕ) : dilate q 0 = 0 := by simp [dilate]

@[simp] theorem dilate_cons (q x : ℕ) (s : Multiset ℕ) :
    dilate q (x ::ₘ s) = (q*x) ::ₘ dilate q s := by simp [dilate]

@[simp] theorem card_dilate (q : ℕ) (s : Multiset ℕ) : (dilate q s).card = s.card := by
  simp [dilate]

@[simp] theorem sum_dilate (q : ℕ) (s : Multiset ℕ) : (dilate q s).sum = q * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih, Nat.mul_add]

theorem G_dilate (q : ℕ) (s : Multiset ℕ) : G (dilate q s) = q * G s := by
  have row (a : ℕ) (t : Multiset ℕ) : gcdSum (q*a) (dilate q t) = q * gcdSum a t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x t ih => simp [ih, Nat.gcd_mul_left, Nat.mul_add]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => rw [dilate_cons, G_cons, ih, row, G_cons, Nat.mul_add]

/-- Scaling by a positive marker preserves all multiplicities. -/
theorem z_dilate {q : ℕ} (hq : 0 < q) (s : Multiset ℕ) :
    z (dilate q s) = q ^ s.card * z s := by
  have hinj : Function.Injective (q * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have prod : (dilate q s).prod = q ^ s.card * s.prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      rw [dilate_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.prod_cons, pow_succ]
      ring
  rw [z, prod, z, Nat.mul_assoc, dilate, Multiset.toFinset_map, prod_image hinj.injOn]
  simp only [Multiset.count_map_eq_count' _ _ hinj]

theorem z_add {s t : Multiset ℕ} (h : Disjoint s t) : z (s+t) = z s * z t := by
  have left {u v : Multiset ℕ} (huv : Disjoint u v) :
      ∏ x ∈ u.toFinset, ((u+v).count x).factorial = ∏ x ∈ u.toFinset, (u.count x).factorial := by
    refine prod_congr rfl fun x hx => ?_
    have hnot := Multiset.disjoint_left.mp huv (Multiset.mem_toFinset.mp hx)
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, Nat.add_zero]
  unfold z
  rw [Multiset.prod_add, Multiset.toFinset_add, prod_union (Multiset.disjoint_toFinset.mpr h),
    left h, add_comm s t, left h.symm]
  ring

variable {ι : Type*}

theorem z_sum (I : Finset ι) (f : ι → Multiset ℕ)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    z (∑ i ∈ I, f i) = ∏ i ∈ I, z (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [z]
  | @insert i I hi ih =>
    have dis : Disjoint (f i) (∑ j ∈ I, f j) := by
      apply Multiset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨j, hj, h'⟩ := Multiset.mem_sum.mp hb
      have hij := h i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
      exact Multiset.disjoint_left.mp hij ha h'
    have prev := ih fun a ha b hb => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    rw [sum_insert hi, prod_insert hi, z_add dis, prev]

theorem cross_sum (s : Multiset ℕ) (I : Finset ι) (f : ι → Multiset ℕ) :
    cross s (∑ i ∈ I, f i) = ∑ i ∈ I, cross s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [sum_insert hi, sum_insert hi, cross_add_right, ih]

/-- The index order counts each pair of distinct classes once. -/
theorem G_sum [LinearOrder ι] (I : Finset ι) (f : ι → Multiset ℕ) :
    G (∑ i ∈ I, f i) =
      (∑ i ∈ I, G (f i)) + ∑ i ∈ I, ∑ j ∈ I with i < j, cross (f i) (f j) := by
  induction I using Finset.induction_on_min with
  | empty => simp
  | insert a I ha ih =>
    have h : a ∉ I := fun h => lt_irrefl a (ha a h)
    have first : {j ∈ insert a I | a < j} = I := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha]
    have rest : (∑ i ∈ I, ∑ j ∈ insert a I with i < j, cross (f i) (f j)) =
        ∑ i ∈ I, ∑ j ∈ I with i < j, cross (f i) (f j) := by
      refine sum_congr rfl fun i hi => ?_
      rw [filter_insert, ite_eq_right (not_lt_of_ge (ha i hi).le)]
    rw [sum_insert h, G_add, ih, cross_sum, sum_insert h, sum_insert h, first, rest]
    omega

/-- The cycle type obtained by marking all classes and taking their union. -/
def pack (I : Finset ι) (q : ι → ℕ) (f : ι → Multiset ℕ) : Multiset ℕ :=
  ∑ i ∈ I, dilate (q i) (f i)

@[simp] theorem card_pack (I : Finset ι) (q : ι → ℕ) (f : ι → Multiset ℕ) :
    (pack I q f).card = ∑ i ∈ I, (f i).card := by simp [pack, Multiset.card_sum]

@[simp] theorem sum_pack (I : Finset ι) (q : ι → ℕ) (f : ι → Multiset ℕ) :
    (pack I q f).sum = ∑ i ∈ I, q i * (f i).sum := by
  classical
  unfold pack
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih => rw [sum_insert ha, sum_insert ha, Multiset.sum_add, ih, sum_dilate]

end GraphCounting.Wilf.Markers
