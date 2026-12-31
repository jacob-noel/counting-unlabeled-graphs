module

public import GraphCounting.Wilf.InsertionStripCount

/-! # Local costs in the generating function

Each orbit has a fixed number of edges. Its two endpoints contribute
that number of marks independently, according to their respective sides
and the orbit bit. The sum of the orbit sizes is the number of pairs.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

/-- Number of unordered positions controlled by one bit. -/
def size (o : PairOrbit σ) := Nat.card (orbitGraph o).edgeSet

theorem size_card (o : PairOrbit σ) : size o = (orbitGraph o).edgeFinset.card := by
  rw [size, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  rfl

theorem size_pos (o : PairOrbit σ) : 0 < size o := by
  rw [size_card, card_pos]
  refine Quotient.inductionOn o ?_
  rintro ⟨⟨u,v⟩,ne⟩
  exact ⟨s(u,v), SimpleGraph.mem_edgeFinset.mpr ⟨ne,rfl⟩⟩

theorem sum_size [Fintype (PairOrbit σ)] : ∑ o : PairOrbit σ, size o = n.choose 2 := by
  have h : Fixes σ ⊤ := by intro i j; simp
  let K : Fixed σ := ⟨⊤,h⟩
  have all (o) : orbitBits K o := by
    refine Quotient.inductionOn o ?_
    rintro ⟨⟨u,v⟩,ne⟩
    exact ne
  have edges : Nat.card K.val.edgeSet = n.choose 2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two.trans (by rw [Fintype.card_fin])
  have eq (o : PairOrbit σ) := degree_sum (orbitGraph_fixed o)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← edges, ← degree_sum h, mul_sum]
  simp_rw [show ∀ c, cycleDegree (⊤ : SimpleGraph (Fin n)) (σ := σ) c =
    ∑ o : PairOrbit σ, cycleDegree (orbitGraph o) c from fun c => by
      simpa only [all, ite_true] using degree_by_orbit K c, size, ← eq, mul_sum]
  exact sum_comm

def orbitCost (side : Cycles σ → Bool) (o : PairOrbit σ) (e : Prop) :=
  ∑ c, cycleLen c * orbitCharge side c o e

private theorem endpoints (u v : Fin n) (f : Cycles σ → ℕ)
    (zero : ∀ c, classOf σ u ≠ c → classOf σ v ≠ c → f c = 0) :
    ∑ c, f c = ∑ c ∈ {classOf σ u, classOf σ v}, f c := by
  symm
  refine sum_subset (subset_univ _) fun c _ hc => ?_
  exact zero c (fun e => hc (mem_insert.mpr (Or.inl e.symm)))
    (fun e => hc (mem_insert.mpr (Or.inr (mem_singleton.mpr e.symm))))

private theorem ends_pair {u v : Fin n} (ne : u ≠ v) :
    (∑ c ∈ {classOf σ u, classOf σ v},
      cycleLen c * cycleDegree (orbitGraph (pairClass σ u v ne)) c) =
      2 * size (pairClass σ u v ne) := by
  rw [← endpoints u v _ (fun c hu hv => by rw [away_degree ne c hu hv, mul_zero])]
  exact degree_sum (orbitGraph_fixed _)

theorem end_size {u v : Fin n} (ne : u ≠ v) (h : classOf σ u ≠ classOf σ v) :
    cycleLen (classOf σ u) * cycleDegree (orbitGraph (pairClass σ u v ne)) (classOf σ u) =
      size (pairClass σ u v ne) := by
  have eq := ends_pair (σ := σ) ne
  rw [sum_pair h] at eq
  have same :
      cycleLen (classOf σ v) * cycleDegree (orbitGraph (pairClass σ u v ne)) (classOf σ v) =
      cycleLen (classOf σ u) * cycleDegree (orbitGraph (pairClass σ u v ne)) (classOf σ u) := by
    let x := cycleLen (classOf σ u)
    let y := cycleLen (classOf σ v)
    rw [between_degree ne rfl rfl h, pairClass_swap σ _ _ ne,
      between_degree ne.symm rfl rfl (Ne.symm h), Nat.gcd_comm]
    change y * (x / x.gcd y) = x * (y / x.gcd y)
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left x y),
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right x y), mul_comm]
  omega

def endCost (e : Prop) (b : Bool) := if e ↔ b = false then 1 else 0

theorem orbitCost_pair (side : Cycles σ → Bool) {u v : Fin n} (ne : u ≠ v) (e : Prop) :
    orbitCost side (pairClass σ u v ne) e =
      size (pairClass σ u v ne) *
        (endCost e (side (classOf σ u)) + endCost e (side (classOf σ v))) := by
  have eq := ends_pair (σ := σ) ne
  rw [orbitCost, endpoints u v _ (fun c hu hv => by simp [orbitCharge, away_degree ne c hu hv])]
  by_cases h : classOf σ u = classOf σ v
  · rw [h, pair_eq_singleton, sum_singleton] at eq ⊢
    by_cases test : e ↔ side (classOf σ v) = false
    · simp only [orbitCharge, endCost, test, ite_true, eq]
      omega
    · simp [orbitCharge, endCost, test]
  · have left := end_size ne h
    have right := end_size ne.symm (Ne.symm h)
    rw [← pairClass_swap σ u v ne] at right
    rw [sum_pair h, mul_add]
    simp only [orbitCharge, endCost, mul_ite, left, right, mul_zero, mul_one]

theorem cell_size (v : AllColumns side a) (i : Fin a) : size (cellOrbit (v,i)) = 1 := by
  have h : row v.1 i ≠ col v.1 v.2 := fun e =>
    cells_ne v.1 v.2 i (fixed_class (on_side v.1 i).1 e)
  have hr : cycleLen (row v.1 i) = 1 := fixed_length (on_side v.1 i).1
  have hc : cycleLen (col v.1 v.2) = 1 := fixed_length v.2.property.1
  unfold row at h hr
  unfold col at h hc
  rw [cellOrbit, ← end_size (cells_ne v.1 v.2 i) h,
    between_degree _ rfl rfl h]
  simp [hr, hc]

theorem size_partition (side : Cycles σ → Bool) (a : ℕ) :
    Fintype.card (AllColumns side a) * a + (∑ o : Outside side a, size o.val) =
      n.choose 2 := by
  let := Fintype.ofFinite (PairOrbit σ)
  have eq := sum_size (σ := σ)
  rw [← Equiv.sum_comp (positions side a), Fintype.sum_sum_type, Fintype.sum_prod_type] at eq
  change (∑ v : AllColumns side a, ∑ i : Fin a, size (cellOrbit (v,i))) +
    (∑ o : Outside side a, size o.val) = _ at eq
  simp only [cell_size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at eq
  refine Eq.trans ?_ eq
  congr 1
  exact sum_congr (by ext; simp) fun _ _ => rfl

end GraphCounting.Wilf.Insertion.Strip
