module

public import GraphCounting.Wilf.InsertionDegrees
public import GraphCounting.Wilf.InsertionColumns
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Proposition 9.2 for the ordinary fixed graphs

All powers of the cycle markers are ordinary vertex degrees. The edge-end
variable is retained up to n(n−1), which includes every simple graph.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

variable {R : Type*} [CommRing R] {n : ℕ} {σ : Equiv.Perm (Fin n)}

open scoped Classical

/-- Sum of cycle degrees weighted by cycle lengths. -/
theorem degree_sum {G : SimpleGraph (Fin n)} (h : Fixes σ G) :
    ∑ c : Cycles σ, cycleLen c * cycleDegree G c = 2 * Nat.card G.edgeSet := by
  have he : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    rfl
  rw [he, ← SimpleGraph.sum_degrees_eq_twice_card_edges,
    ← Finset.sum_fiberwise Finset.univ (classOf σ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have eq : (Finset.univ.filter fun v => classOf σ v = c) = vertices c := by
    ext v
    simp
  rw [eq, cycleLen]
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [cycleDegree_eq h ((mem_vertices c v).mp hv), Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]

private theorem degree_count (G : SimpleGraph (Fin n)) (c : Cycles σ) :
    cycleDegree G c = ∑ v, if G.Adj c.out v then 1 else 0 := by
  rw [cycleDegree, Nat.card_eq_fintype_card, Finset.sum_boole, Nat.cast_id]
  exact Fintype.card_subtype (G.Adj c.out)

/-- For a fixed graph the neighbors of c.out are partitioned by the
selected pair orbits. -/
theorem degree_by_orbit [Fintype (PairOrbit σ)]
    (G : {G : SimpleGraph (Fin n) // Fixes σ G}) (c : Cycles σ) :
    cycleDegree G.val c = ∑ o, if orbitBits G o then cycleDegree (orbitGraph o) c else 0 := by
  simp only [degree_count]
  have distribute (o : PairOrbit σ) :
      (if orbitBits G o then ∑ v, if (orbitGraph o).Adj c.out v then 1 else 0 else 0) =
        ∑ v, if orbitBits G o then (if (orbitGraph o).Adj c.out v then 1 else 0) else 0 := by
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [distribute]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (PairOrbit σ)))]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : c.out = v
  · subst v
    simp
  have edge (o : PairOrbit σ) :
      (orbitGraph o).Adj c.out v ↔ pairClass σ c.out v h = o :=
    ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩
  rw [Finset.sum_eq_single_of_mem (pairClass σ c.out v h) (Finset.mem_univ _)]
  · have e : orbitBits G (pairClass σ c.out v h) = G.val.Adj c.out v := rfl
    simp [edge, e]
  · intro o _ ho
    simp [edge, Ne.symm ho]

/-- A product over the chosen orbits gives the degree monomial. -/
theorem weight_by_orbit [Fintype (PairOrbit σ)] (x : Cycles σ → R)
    (G : {G : SimpleGraph (Fin n) // Fixes σ G}) :
    ∏ c, x c ^ cycleDegree G.val c = ∏ o, if orbitBits G o then orbitWeight x o else 1 := by
  simp_rw [degree_by_orbit, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun o _ => ?_
  by_cases h : orbitBits G o <;> simp [h, orbit_degree_product]

/-- The independent orbit choices enumerate the actual fixed graphs. -/
theorem graph_product [Fintype (PairOrbit σ)]
    [Fintype {G : SimpleGraph (Fin n) // Fixes σ G}] (x : Cycles σ → R) :
    (∑ G : {G : SimpleGraph (Fin n) // Fixes σ G}, ∏ c, x c ^ cycleDegree G.val c) =
      ∏ o, (1 + orbitWeight x o) := by
  let value (o : PairOrbit σ) (b : Prop) : R := if b then orbitWeight x o else 1
  have split (o) : 1 + orbitWeight x o = ∑ b : Prop, value o b := by
    rw [← Equiv.sum_comp Equiv.propEquivBool.symm, Fintype.sum_bool]
    simp [value, Equiv.propEquivBool, add_comm]
  simp_rw [split]
  rw [Fintype.prod_sum value]
  exact Fintype.sum_equiv (fixedGraphEquiv σ) _ _ (weight_by_orbit x)

/-- Cycle markers include the length-weighted edge-end variable. -/
def marks (z : R) (x : Cycles σ → R) : Cycles σ → R := fun c => x c * z^(cycleLen c)

theorem marks_nilpotent {z : R} (hz : IsNilpotent z) (x : Cycles σ → R)
    (c : Cycles σ) : IsNilpotent (marks z x c) := by
  obtain ⟨k,hk⟩ := hz
  refine ⟨k, ?_⟩
  rw [marks, mul_pow, ← pow_mul, mul_comm (cycleLen c), pow_mul, hk,
    zero_pow (cycleLen_pos _).ne', mul_zero]

/-- Proposition 9.2. In particular it holds in the ring modulo z^(D+1),
for every permutation and every choice of cycle markers. -/
theorem fixed_graph_determinant [Fintype {G : SimpleGraph (Fin n) // Fixes σ G}]
    {z : R} (hz : IsNilpotent z) (x : Cycles σ → R) :
    (∑ G : {G : SimpleGraph (Fin n) // Fixes σ G},
      z^(2 * Nat.card G.val.edgeSet) * ∏ c, x c ^ cycleDegree G.val c) =
      (symbolMatrix (marks z x)).det * Ring.inverse (outside (marks z x)) := by
  let := Fintype.ofFinite (PairOrbit σ)
  rw [← symbol_product (marks_nilpotent hz x), ← graph_product]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp only [marks, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, degree_sum G.property]
  rw [mul_comm]


theorem ends_bound (G : SimpleGraph (Fin n)) :
    2 * Nat.card G.edgeSet ≤ 2 * n.choose 2 := by
  have he : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    rfl
  rw [he]
  exact Nat.mul_le_mul_left _ (by simpa using G.card_edgeFinset_le_card_choose_two)

/-- The unrestricted input in §10.3. The coefficient sum on z keeps
all possible edge counts, even in the presence of zero divisors. -/
theorem extract_fixed {A : Type*} [CommRing A] {z : R} (hz : IsNilpotent z)
    (extract : R →+ A) (he : ∀ j ≤ 2*n.choose 2, extract (z^j) = 1)
    (σ : Equiv.Perm (Fin n)) :
    extract ((symbolMatrix (marks z (fun _ : Cycles σ => 1))).det *
      Ring.inverse (outside (marks z (fun _ : Cycles σ => 1)))) =
      (Nat.card {G : SimpleGraph (Fin n) // Fixes σ G} : A) := by
  let := Fintype.ofFinite {G : SimpleGraph (Fin n) // Fixes σ G}
  rw [← fixed_graph_determinant hz, map_sum, Nat.card_eq_fintype_card]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  simp only [fun G : SimpleGraph (Fin n) => he _ (ends_bound G)]
  simp

end GraphCounting.Wilf.Insertion
