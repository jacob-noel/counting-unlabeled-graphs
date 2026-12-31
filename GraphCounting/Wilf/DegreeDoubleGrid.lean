module

public import GraphCounting.Wilf.DegreeEdges

/-! # Two copies of the grid for the cost window in §11.3

Before the row sum is complete, negative and positive Laurent exponents
can coincide modulo the grid order. Record the two contributions separately.
A term marked by u^p v^q carries a factor z^(p+q), so each index individually
fits the existing grid. For a fixed offset η, keep precisely those pairs
with 0 ≤ η+p−q ≤ L, after multiplying all the cycle factors.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Cost

open Finset Fourier LaurentPolynomial Coloring LocalDivision.Unrestricted

variable {A : Type} [CommRing A] {h n D L η p q : ℕ} [Fact h.Prime] {z : A}

def doubleTest (g : Grid h A) (η L : ℕ) (i j : ZMod h) :=
  ∑ p ∈ range h, g.test {p} i * g.test ((range h).filter fun q => q ≤ η+p ∧ η+p ≤ q+L) j

def doubleMean (g : Grid h A) (η L : ℕ) (F : A → A → A) : A :=
  g.mean fun i => g.mean fun j => doubleTest g η L i j * F (g.point i) (g.point j)

theorem doubleMean_sum (g : Grid h A) (η L : ℕ) {ι : Type} (s : Finset ι)
    (F : ι → A → A → A) :
    doubleMean g η L (fun u v => ∑ i ∈ s, F i u v) =
      ∑ i ∈ s, doubleMean g η L (F i) := by
  simp only [doubleMean, mul_sum, Grid.mean_sum]

private theorem doubleMean_add (g : Grid h A) (η L : ℕ) (F G : A → A → A) :
    doubleMean g η L (fun u v => F u v + G u v) = doubleMean g η L F + doubleMean g η L G := by
  simp only [doubleMean, Grid.mean, mul_add, sum_add_distrib]

private theorem cutoff_shift (η L p q : ℕ) (a : A) :
    costSum L (C a * T (η + (p : ℤ) - q)) = if q ≤ η+p ∧ η+p ≤ q+L then a else 0 := by
  by_cases hq : q ≤ η+p
  · rw [show (η : ℤ) + p - q = ↑(η+p-q : ℕ) by omega, cutoff_term]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (fun e => hq e.1), ← single_eq_C_mul_T]
    change (∑ i ∈ range (L+1), (AddMonoidAlgebra.single (η + (p : ℤ) - q) a).coeff (i : ℤ)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

theorem doubleMean_term (g : Grid h A) (η L : ℕ) (a : A) (hp : p < h) (hq : q < h) :
    doubleMean g η L (fun u v => u^p * v^q * a) =
      costSum L (C a * T (η + (p : ℤ) - q)) := by
  let S (r : ℕ) := (range h).filter fun d => d ≤ η+r ∧ η+r ≤ d+L
  have pair (r : ℕ) (hr : r ∈ range h) :
      (g.mean fun i => g.mean fun j =>
        g.test {r} i * g.test (S r) j * (g.point i ^ p * g.point j ^ q * a)) =
        if r = p then (if q ∈ S r then a else 0) else 0 := by
    have rearrange (i j : ZMod h) :
        g.test {r} i * g.test (S r) j * (g.point i ^ p * g.point j ^ q * a) =
          g.test (S r) j * g.point j ^ q * (g.test {r} i * g.point i ^ p * a) := by ac_rfl
    have inner (i : ZMod h) := g.mean_mul (fun j => g.test (S r) j * g.point j ^ q)
      (g.test {r} i * g.point i ^ p * a)
    have hs : ∀ d ∈ S r, d < h := fun d hd => mem_range.mp (mem_filter.mp hd).1
    have small : ∀ d ∈ ({r} : Finset ℕ), d < h := by simpa using mem_range.mp hr
    simp_rw [rearrange, inner, g.degree_test hs hq]
    by_cases e : q ∈ S r
    · simp only [e, ite_true, one_mul]
      rw [g.mean_mul, g.degree_test small hp]
      simp [ite_mul, eq_comm]
    · simp [e, Grid.mean]
  rw [cutoff_shift, doubleMean]
  simp only [doubleTest, sum_mul, Grid.mean_sum]
  rw [sum_congr rfl pair]
  simp [hp, S, hq]

/-- A tagged evaluation and a Laurent polynomial have a common expansion.
The divisibility condition survives products, including arbitrary prefixes. -/
inductive Tagged (z : A) (η : ℕ) : LaurentPolynomial A → (A → A → A) → Prop
  | term {p q : ℕ} {a : A} (ha : z^(p+q) ∣ a) :
      Tagged z η (C a * T (η + (p : ℤ) - q)) (fun u v => u^p * v^q * a)
  | add {P Q : LaurentPolynomial A} {F G : A → A → A}
      (hp : Tagged z η P F) (hq : Tagged z η Q G) :
      Tagged z η (P+Q) (fun u v => F u v + G u v)

namespace Tagged

variable {P Q : LaurentPolynomial A} {F G : A → A → A} {δ : ℕ}

theorem project (t : Tagged z η P F) (g : Grid h A) (L : ℕ)
    (hz : z^(D+1) = 0) (wide : D < h) :
    doubleMean g η L F = costSum L P := by
  induction t with
  | @term p q a ha =>
    by_cases le : p+q ≤ D
    · exact doubleMean_term g η L a (by omega) (by omega)
    · rw [pow_eq_zero_of_le (show D+1 ≤ p+q by omega) hz, zero_dvd_iff] at ha
      simp [ha, doubleMean, Grid.mean]
  | add _ _ ih jh => rw [doubleMean_add, ih, jh, map_add]

theorem const (z a : A) : Tagged z 0 (C a) (fun _ _ => a) := by
  simpa using term (η := 0) (z := z) (p := 0) (q := 0) (a := a) (by simp)

theorem zero (z : A) (η : ℕ) : Tagged z η 0 (fun _ _ => 0) := by
  simpa using term (η := η) (z := z) (p := 0) (q := 0) (a := 0) (by simp)

theorem mul (hp : Tagged z η P F) (hq : Tagged z δ Q G) :
    Tagged z (η+δ) (P*Q) (fun u v => F u v * G u v) := by
  induction hp with
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | @term p q a ha =>
    induction hq with
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | @term r s b hb =>
      have dvd : z^(p+r+(q+s)) ∣ a*b := by
        rw [show p+r+(q+s) = (p+q)+(r+s) by omega, pow_add]
        exact mul_dvd_mul ha hb
      have e := term (η := η+δ) dvd
      rw [map_mul, show ((η+δ : ℕ) : ℤ) + ↑(p+r) - ↑(q+s) =
        (η + (p : ℤ) - q) + (δ + (r : ℤ) - s) by omega, T_add] at e
      simp only [pow_add] at e
      convert e using 1
      · ac_rfl
      · funext u v; dsimp only; ac_rfl

theorem sum {ι : Type} (s : Finset ι) {P : ι → LaurentPolynomial A} {F : ι → A → A → A}
    (t : ∀ i ∈ s, Tagged z η (P i) (F i)) :
    Tagged z η (∑ i ∈ s, P i) (fun u v => ∑ i ∈ s, F i u v) := by
  induction s using Finset.cons_induction with
  | empty => simp only [sum_empty]; exact zero z η
  | cons a s ha ih =>
    simp only [sum_cons]
    exact (t a (by simp)).add (ih fun i hi => t i (by simp [hi]))

theorem prod {ι : Type} (s : Finset ι) {P : ι → LaurentPolynomial A} {F : ι → A → A → A}
    {η : ι → ℕ} (t : ∀ i ∈ s, Tagged z (η i) (P i) (F i)) :
    Tagged z (∑ i ∈ s, η i) (∏ i ∈ s, P i) (fun u v => ∏ i ∈ s, F i u v) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const z 1
  | cons a s ha ih =>
    simp only [sum_cons, prod_cons]
    exact (t a (by simp)).mul (ih fun i hi => t i (by simp [hi]))

end Tagged

variable (g : Grid h A) (y : Tuple n (ZMod h)) {r : ℕ}

/-- The unrestricted degree table agrees with the series on every input,
including the Laurent twist. -/
theorem series_table (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L) (char : (L : A) = 0)
    (hr : 0 < r) (x : A) :
    series g z y r x = ∑ s ∈ range (D+1), x^s * weight g y z r s := by
  have hs : ∀ s ∈ range (D+1), s < h := fun s e => by have := mem_range.mp e; omega
  have pal := series_palette g hz pos char y
  rw [show (∑ s ∈ range (D+1), x^s * weight g y z r s) = _ from
    (pal.twist g hz wide hs hr x).symm]
  obtain ⟨κ, _, d, w, expansion⟩ := pal
  rw [select, filter_palette g d w hz wide hs hr (expansion r hr), expansion r hr]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro a ha hmiss
  have large : D+1 ≤ d a := by simpa [ha] using hmiss
  rw [pow_eq_zero_of_le large hz, zero_mul, zero_pow hr.ne', mul_zero]

theorem weight_dvd (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L) (char : (L : A) = 0)
    (hr : 0 < r) {s : ℕ} (hs : s < h) :
    z^(r*s) ∣ weight g y z r s := by
  obtain ⟨κ, _, d, w, expansion⟩ := series_palette g hz pos char y
  rw [weight, select, filter_palette g d w hz wide (by simpa using hs) hr (expansion r hr)]
  apply Finset.dvd_sum
  intro a ha
  have eq := mem_singleton.mp (mem_filter.mp ha).2
  rw [eq, mul_pow, ← pow_mul, Nat.mul_comm s r]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- A joined cycle carries only nonnegative cost. Its degree s term has
cost at most r*s, so it may share the positive marker with low cycles. -/
theorem tag_joined (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (pos : 0 < L) (char : (L : A) = 0) {S : Finset ℕ} (hs : ∀ s ∈ S, s < n)
    (hr : 0 < r) :
    Tagged z 0 (joined g y S z r)
      (fun u _ => ∑ s ∈ S, weight g y z r s * u^(r*min s (n-1-s))) := by
  rw [join_cycle g y hz wide hn pos char hs hr]
  refine Tagged.sum S (F := fun s u _ => weight g y z r s * u^(r*min s (n-1-s))) ?_
  intro s hS
  have dvd : z^(r*min s (n-1-s)+0) ∣ weight g y z r s := by
    refine dvd_trans (pow_dvd_pow z ?_) (weight_dvd g y hz wide pos char hr ((hs s hS).trans hn))
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left _ (min_le_left _ _)
  have t := Tagged.term (η := 0) dvd
  simp only [Nat.cast_zero, zero_add, sub_zero, pow_zero, mul_one] at t
  simpa only [mul_comm (weight g y z r s)] using t

private theorem tag_power (b : Bool) (x a : A) {s : ℕ} (dvd : z^(r*s) ∣ a) :
    Tagged z η (T (η : ℤ) * ((C x * T (twist r b))^s * C a))
      (fun u v => (x * (if b then v else u)^r)^s * a) := by
  rw [mul_pow, T_pow, mul_right_comm (C x ^ s), ← map_pow, ← map_mul,
    mul_left_comm, ← T_add]
  have ha : z^(r*s) ∣ x^s * a := dvd_mul_of_dvd_right dvd _
  cases b
  · have e := Tagged.term (η := η) (p := r*s) (q := 0) (by simpa using ha : z^(r*s+0) ∣ x^s*a)
    simp only [twist, Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_zero, sub_zero,
      pow_zero, mul_one, mul_pow, ← pow_mul] at e ⊢
    convert e using 1
    · rw [mul_comm (s : ℤ)]
    · funext u v; ac_rfl
  · have e := Tagged.term (η := η) (p := 0) (q := r*s) (by simpa using ha : z^(0+r*s) ∣ x^s*a)
    simp only [twist, ite_true, Nat.cast_mul, Nat.cast_zero, add_zero, pow_zero, one_mul,
      mul_pow, ← pow_mul, mul_neg, ← sub_eq_add_neg] at e ⊢
    convert e using 1
    · rw [mul_comm (s : ℤ)]
    · funext u v; ac_rfl

/-- The same table supplies both the scalar computation and its Laurent
specialization. The fixed offset need not be sampled on the grid. -/
theorem tag_series (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L) (char : (L : A) = 0)
    (hr : 0 < r) (η : ℕ) (b : Bool) (x : A) :
    Tagged z η (T (η : ℤ) * series (g.map C) (C z) y r (C x * T (twist r b)))
      (fun u v => series g z y r (x * (if b then v else u)^r)) := by
  have nil : (C z : LaurentPolynomial A) ^ (D+1) = 0 := by rw [← map_pow, hz, map_zero]
  have hl : (L : LaurentPolynomial A) = 0 := by rw [← map_natCast C, char, map_zero]
  have eq (s : ℕ) : weight (g.map C) y (C z) r s = C (weight g y z r s) :=
    select_map g C (show IsNilpotent z from ⟨_,hz⟩) {s} y hr
  simp only [series_table _ y nil wide pos hl hr, series_table g y hz wide pos char hr, eq, mul_sum]
  refine Tagged.sum (range (D+1))
    (F := fun s u v => (x * (if b then v else u)^r)^s * weight g y z r s) ?_
  intro s hs
  exact tag_power b x _ (weight_dvd g y hz wide pos char hr (by have := mem_range.mp hs; omega))

theorem tag_cycleEdge (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L)
    (char : (L : A) = 0) (hr : 0 < r) (S : Finset ℕ) (b : Bool) (x : ZMod h) :
    Tagged z (base n r b) (Strip.cycleEdge g z y S r b x)
      (fun u v => series g z y r (g.point x * (if b then v else u)^r) *
        (g.normal * g.test (sideSet n S b) x)) :=
  (tag_series g y hz wide pos char hr _ b (g.point x)).mul
    (Tagged.const z (g.normal * g.test (sideSet n S b) x))

open LocalDivision

variable {σ : Equiv.Perm (Fin n)}

/-- Degree markers for the simultaneous row and cost tests. -/
def twoMarkers (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) (u v : A) (c : Cycles σ) :=
  g.point (x c) * (if side c then v else u) ^ cycleLen c

theorem tag_rowEdge (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L) (char : (L : A) = 0)
    (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :
    Tagged z (totalBase side) (Strip.rowEdge g z S side x y)
      (fun u v => (kernelWeight g y *
        ∏ c, series g z y (cycleLen c) (twoMarkers g side x u v c)) *
        Strip.filterWeight g S side x) := by
  have t := Tagged.prod (univ : Finset (Cycles σ))
    (P := fun c => Strip.cycleEdge g z y S (cycleLen c) (side c) (x c))
    (η := fun c => base n (cycleLen c) (side c))
    (F := fun c u v => series g z y (cycleLen c) (twoMarkers g side x u v c) *
      (g.normal * g.test (sideSet n S (side c)) (x c)))
    (fun c _ => tag_cycleEdge g y hz wide pos char (cycleLen_pos c) S (side c) (x c))
  simpa only [Nat.zero_add, Strip.rowEdge, totalBase, prod_mul_distrib, Strip.filterWeight,
    mul_assoc] using (Tagged.const z (kernelWeight g y)).mul t

/-- For each pair of cost points this takes one determinant, with all rows
past the prefix averaged inside the matrix. -/
def mixedValue (z : A) (S : Finset ℕ) (side : Cycles σ → Bool)
    (x : Cycles σ → ZMod h) (w : List (ZMod h)) (u v : A) :=
  let X := twoMarkers g side x u v
  _root_.Ring.inverse (outside (marks z X)) *
    (g.normal^w.length * (partialRows g.normal (markedRows g z X) w).det) *
    Strip.filterWeight g S side x

/-- A row prefix evaluates the sum of the actual Laurent cost windows.
The support argument need only be made on completed tuples. -/
theorem doubleMean_prefix (hz : z^(D+1) = 0) (wide : D < h) (pos : 0 < L)
    (char : (L : A) = 0) (S : Finset ℕ) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h)
    (w : List (ZMod h)) (hw : w.length ≤ n+1) (limit : ℕ) :
    doubleMean g (totalBase side) limit (mixedValue g z S side x w) =
      ∑ y : Tuple n (ZMod h) with (List.ofFn y).take w.length = w,
        costSum limit (Strip.rowEdge g z S side x y) := by
  unfold mixedValue
  simp only [marked_prefix g hz _ w hw, sum_mul]
  rw [doubleMean_sum]
  exact sum_congr rfl fun y _ => (tag_rowEdge g y hz wide pos char S side x).project g limit hz wide

end GraphCounting.Wilf.Insertion.Cost
