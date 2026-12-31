module

public import GraphCounting.Wilf.InsertionStripGrid
public import GraphCounting.Wilf.InsertionStripColumns

/-! # Multiplying column factors at a pattern prefix

A prefix fixes the status of each column and each outside bit. The
proof permits simultaneous partial information in several columns.
The two products below sum all the realizations of all completions,
allowing arbitrary weights on both values of each orbit bit.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    {A : Type} [CommSemiring A]

local instance pairFinite (σ : Equiv.Perm (Fin n)) : Fintype (PairOrbit σ) :=
  Fintype.ofFinite _

abbrev AllColumns (side : Cycles σ → Bool) (a : ℕ) := Σ B : Block side a, Column B

structure Prefix (side : Cycles σ → Bool) (a : ℕ) where
  columns : AllColumns side a → ColumnPrefix a
  outside : Outside side a → Option Bool

def permits (s : Option Bool) (e : Prop) := ∀ b, s = some b → (e ↔ b = true)

def Prefix.accepts (p : Prefix side a) (P : Pattern side a) :=
  (∀ v, (p.columns v).accepts (P.1 v.1 v.2)) ∧
    (∀ o, permits (p.outside o) (P.2 o))

abbrev Coordinates (side : Cycles σ → Bool) (a : ℕ) :=
  (AllColumns side a → Fin a → Prop) × (Outside side a → Prop)

/-- Read all edge bits without merging singleton columns. -/
def coordinate (side : Cycles σ → Bool) (a : ℕ) : Record side a ≃ Coordinates side a :=
  (Equiv.ofBijective edgeBits ⟨edgeBits_injective,edgeBits_surjective⟩).trans
    ((Equiv.arrowCongr (positions side a).symm (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))))

theorem coordinate_mask (R : Record side a) (v : AllColumns side a) :
    readMask v.1.1 ((coordinate side a R).1 v) = mask R.1 R.2 v.1 v.2 := by
  ext i
  rw [mem_readMask]
  change (edgeBits R (cellOrbit (v,i)) ↔ v.1.1 = false) ↔ _
  rw [bits_cell R v.1 v.2 i]
  cases v.1.1 <;> simp

theorem coordinate_symbol (R : Record side a) (v : AllColumns side a) :
    symbol (readMask v.1.1 ((coordinate side a R).1 v)) = R.1.1 v.1 v.2 := by
  rw [coordinate_mask, symbol_mask]

theorem coordinate_outside (R : Record side a) (o : Outside side a) :
    (coordinate side a R).2 o = R.1.2 o := propext (bits_outside R o)

def Prefix.product (p : Prefix side a) (w : PairOrbit σ → Prop → A) :=
  (∏ v : AllColumns side a, columnValue v.1.1 (p.columns v) (fun i => w (cellOrbit (v,i)))) *
    ∏ o : Outside side a, factor (permits (p.outside o)) (w o.val)

private theorem guarded (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)]
    (x y : A) : (if p ∧ q then x*y else 0) = (if p then x else 0) * (if q then y else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

private theorem coordinate_product
    (fee : AllColumns side a → (Fin a → Prop) → A)
    (p : Prefix side a) (w : PairOrbit σ → Prop → A) (R : Record side a) :
    (if p.accepts R.1 then (∏ v, fee v ((coordinate side a R).1 v)) *
      ∏ o, w o (edgeBits R o) else 0) =
      (if ∀ v, (p.columns v).accepts (symbol (readMask v.1.1 ((coordinate side a R).1 v))) then
        ∏ v : AllColumns side a, fee v ((coordinate side a R).1 v) * ∏ i : Fin a,
          w (cellOrbit (v,i)) ((coordinate side a R).1 v i) else 0) *
      (if ∀ o, permits (p.outside o) ((coordinate side a R).2 o) then
        ∏ o : Outside side a, w o.val ((coordinate side a R).2 o) else 0) := by
  rw [← Equiv.prod_comp (positions side a), Fintype.prod_sum_type, Fintype.prod_prod_type]
  have outside : (∏ o : Outside side a, w o.val (edgeBits R o.val)) =
      ∏ o : Outside side a, w o.val (R.1.2 o) := prod_congr rfl fun o _ =>
    congrArg (w o.val) (propext (bits_outside R o))
  simp only [Prefix.accepts, coordinate_symbol, coordinate_outside]
  rw [← outside, prod_mul_distrib, ← mul_assoc]
  exact @guarded A _ _ _ _ _ (Classical.propDecidable _) _ _

/-- A local multiplicative factor allows the same expansion to count
realizations or to select a single realization per pattern. -/
theorem Prefix.combine (p : Prefix side a)
    (w : PairOrbit σ → Prop → A) (fee : AllColumns side a → (Fin a → Prop) → A) :
    (∏ v : AllColumns side a, ∑ f : Fin a → Prop,
      if (p.columns v).accepts (symbol (readMask v.1.1 f)) then
        fee v f * ∏ i, w (cellOrbit (v,i)) (f i) else 0) *
      (∏ o : Outside side a, factor (permits (p.outside o)) (w o.val)) =
      ∑ R : Record side a, if p.accepts R.1 then
        (∏ v, fee v ((coordinate side a R).1 v)) * ∏ o, w o (edgeBits R o) else 0 := by
  let colOK (v : AllColumns side a) (f : Fin a → Prop) :=
    (p.columns v).accepts (symbol (readMask v.1.1 f))
  let colW (v : AllColumns side a) (f : Fin a → Prop) := fee v f * ∏ i, w (cellOrbit (v,i)) (f i)
  let outOK (o : Outside side a) := permits (p.outside o)
  let outW (o : Outside side a) := w o.val
  simp only [factor_sum]
  rw [independent colOK colW, independent outOK outW, sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (coordinate side a) _ _ (coordinate_product fee p w)

theorem Prefix.product_eq (p : Prefix side a) (w : PairOrbit σ → Prop → A) :
    p.product w = ∑ R : Record side a, if p.accepts R.1 then ∏ o, w o (edgeBits R o) else 0 := by
  simpa only [product, columnValue_eq, one_mul, prod_const_one] using p.combine w (fun _ _ => 1)

section Laurent

open LaurentPolynomial Cost
variable {R : Type} [CommRing R]

/-- Both alternatives for an outside bit carry a cost, even when the
edge is omitted. -/
def monomial (z : R) (side : Cycles σ → Bool) (x : Cycles σ → R)
    (o : PairOrbit σ) (e : Prop) : LaurentPolynomial R :=
  T (↑(∑ c, cycleLen c * orbitCharge side c o e) : ℤ) *
    if e then orbitWeight (marks (C z) (fun c => C (x c))) o else 1

theorem orbit_sum (side : Cycles σ → Bool) (G : Fixed σ) :
    (∑ o, ∑ c, cycleLen c * orbitCharge side c o (orbitBits G o)) =
      total G.val (side ∘ classOf σ) := by
  rw [sum_comm, by_cycle G.property]
  simp_rw [charge_by_orbit, mul_sum]

theorem term_product (z : R) (side : Cycles σ → Bool) (x : Cycles σ → R) (G : Fixed σ) :
    term z side x G = ∏ o, monomial z side x o (orbitBits G o) := by
  simp only [monomial, prod_mul_distrib]
  rw [← power_sum, orbit_sum, ← weight_by_orbit]
  simp only [term, marks, mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum,
    degree_sum G.property]
  ac_rfl

/-- The product computes Φ at a prefix before the coefficient cutoff.
Star factors sum over the actual positions, unlike a count of codes. -/
theorem Prefix.phi_eq (p : Prefix side a) (z : R) (x : Cycles σ → R) :
    prefixPhi z x p.accepts = p.product (monomial z side x) := by
  rw [prefixPhi, Prefix.product_eq, Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : p.accepts P
  · rw [ite_eq_left h]
    exact sum_congr rfl fun f _ => by rw [term_product, orbit_bits, ite_eq_left h]
  · rw [ite_eq_right h]
    exact (sum_eq_zero fun _ _ => ite_eq_right h).symm

/-- The computed complete edge equals the sum of all retained pattern
tables below it. No test is made on any proper factor. -/
theorem Prefix.join {h : ℕ} [Fact h.Prime] {B : Type} [CommRing B]
    (p : Prefix side a) (g : Fourier.Grid h B) (lift : B →+* R) (z : R)
    (extract : R →+ B) (he : ∀ j ≤ 2*n.choose 2, ∀ q, extract (z^j * lift q) = q)
    (k : ℕ) (S : Finset ℕ) (x : Cycles σ → ZMod h) :
    extract (costSum (n*k) (p.product (monomial z side (fun c => lift (g.point (x c)))) *
      C (lift (filterWeight g S side x)))) =
      ∑ P : Pattern side a with p.accepts P ∧ patternCost P ≤ n*k,
        evaluate P (gateAt g S side x) := by
  rw [← Prefix.phi_eq, join_prefix g lift z extract he]

end Laurent

end GraphCounting.Wilf.Insertion.Strip
