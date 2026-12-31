module

public import GraphCounting.Wilf.InsertionProduct
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Degrees in an orbit of unordered pairs

The phase weights appearing in the determinants are the degrees of the
graphs consisting of one orbit. Inside one cycle the two possible neighbors
are at opposite distances. Between distinct cycles the neighbors form
one residue class on the other cycle.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion

variable {R : Type*} [CommRing R] {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- Degree at a representative of the vertex cycle. -/
def cycleDegree (G : SimpleGraph (Fin n)) (c : Cycles σ) : ℕ :=
  Nat.card (G.neighborSet c.out)

theorem cycleDegree_eq {G : SimpleGraph (Fin n)} (h : Fixes σ G)
    {u : Fin n} {c : Cycles σ} (hc : classOf σ u = c) :
    cycleDegree G c = Nat.card (G.neighborSet u) := by
  obtain ⟨k, _, rfl⟩ := phase_exists c u hc
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (σ^k) fun v => (h.pow k _ _).symm

/-- The graph with precisely the edges of orbit o. -/
def orbitGraph (o : PairOrbit σ) : SimpleGraph (Fin n) := graphOfBits (· = o)

theorem orbitGraph_fixed (o : PairOrbit σ) : Fixes σ (orbitGraph o) :=
  graphOfBits_fixes _

theorem orbit_adj {u v : Fin n} (h : u ≠ v) (a b : Fin n) :
    (orbitGraph (pairClass σ u v h)).Adj a b ↔
      ∃ k : ℕ, (σ^k) u = a ∧ (σ^k) v = b ∨ (σ^k) u = b ∧ (σ^k) v = a := by
  constructor
  · rintro ⟨hne, e⟩
    exact (pairClass_eq_iff h hne).mp e.symm
  · intro e
    have hne : a ≠ b := by
      obtain ⟨k, hk⟩ := e
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (σ^k).injective.ne h
      · exact (σ^k).injective.ne h.symm
    exact ⟨hne, ((pairClass_eq_iff h hne).mpr e).symm⟩

theorem away_degree {u v : Fin n} (h : u ≠ v) (c : Cycles σ)
    (hu : classOf σ u ≠ c) (hv : classOf σ v ≠ c) :
    cycleDegree (orbitGraph (pairClass σ u v h)) c = 0 := by
  have empty : (orbitGraph (pairClass σ u v h)).neighborSet c.out = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨k, hk⟩ := (orbit_adj h _ _).mp hb
    rcases hk with ⟨he, _⟩ | ⟨_, he⟩
    · exact hu (by simpa using congrArg (classOf σ) he)
    · exact hv (by simpa using congrArg (classOf σ) he)
  rw [cycleDegree, empty, Nat.card_coe_set_eq, Set.ncard_empty]

private theorem phaseAt {v : Fin n} {d : Cycles σ} (hv : classOf σ v = d) {a b : ℕ} :
    (σ^a) v = (σ^b) v ↔ a ≡ b [MOD cycleLen d] :=
  (isCycleOn_vertices d).pow_apply_eq_pow_apply ((mem_vertices d v).mpr hv)

/-- For a given vertex of cycle c, advancing a full c-turn at a time
visits exactly cycleLen d / gcd(cycleLen c,cycleLen d) neighbors in d. -/
theorem between_degree {u v : Fin n} (h : u ≠ v) {c d : Cycles σ}
    (hu : classOf σ u = c) (hv : classOf σ v = d) (hne : c ≠ d) :
    cycleDegree (orbitGraph (pairClass σ u v h)) c =
      cycleLen d / (cycleLen c).gcd (cycleLen d) := by
  let r := cycleLen c
  let s := cycleLen d
  let g := s.gcd r
  have hs : 0 < s := cycleLen_pos _
  have hm : 0 < s/g := Nat.div_pos (Nat.gcd_le_left r hs) (Nat.gcd_pos_of_pos_left _ hs)
  let point (i : Fin (s/g)) := (σ^(r*i.val)) v
  have inj : Function.Injective point := by
    intro i j e
    have eq := (phaseAt hv).mp (show (σ^(r*i.val)) v = (σ^(r*j.val)) v from e)
    exact Fin.ext ((eq.cancel_left_div_gcd hs).eq_of_lt_of_lt i.isLt j.isLt)
  have range_eq : (orbitGraph (pairClass σ u v h)).neighborSet u = Set.range point := by
    ext b
    rw [SimpleGraph.mem_neighborSet, orbit_adj]
    constructor
    · rintro ⟨k, ⟨hu', rfl⟩ | ⟨_, he⟩⟩
      · have hd : r ∣ k := (isCycleOn_vertices c).pow_apply_eq
          ((mem_vertices c u).mpr hu) |>.mp hu'
        obtain ⟨l, rfl⟩ := hd
        refine ⟨⟨l%(s/g), Nat.mod_lt _ hm⟩, (phaseAt hv).mpr ?_⟩
        have div : s ∣ r*(s/g) := by
          use r/g
          rw [show r*(s/g) = r*s/g from (Nat.mul_div_assoc _ (Nat.gcd_dvd_left s r)).symm,
            show s*(r/g) = s*r/g from (Nat.mul_div_assoc _ (Nat.gcd_dvd_right s r)).symm, mul_comm]
        exact ((Nat.mod_modEq l (s/g)).mul_left' r).of_dvd div
      · exact (hne (by simpa [hu, hv] using congrArg (classOf σ) he.symm)).elim
    · rintro ⟨i, rfl⟩
      refine ⟨r*i.val, Or.inl ⟨?_, rfl⟩⟩
      exact ((isCycleOn_vertices c).pow_apply_eq ((mem_vertices c u).mpr hu)).mpr
        (dvd_mul_right _ _)
  rw [cycleDegree_eq (orbitGraph_fixed _) hu, range_eq, Nat.card_coe_set_eq,
    Set.ncard_range_of_injective inj, Nat.card_fin, Nat.gcd_comm]

/-- In one cycle there are two neighbors unless the distance is half
a turn, in which case the neighbors coincide. -/
theorem within_degree (c : Cycles σ) {t : ℕ} (ht : t < cycleLen c)
    (hne : c.out ≠ (σ^t) c.out) :
    cycleDegree (orbitGraph (pairClass σ _ _ hne)) c =
      if 2*t = cycleLen c then 1 else 2 := by
  let r := cycleLen c
  have pos : 0 < t := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
  have rev : (σ^(r-t)) ((σ^t) c.out) = c.out := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ht.le]
    exact (phase_zero_iff c).mpr (dvd_refl _)
  have pair : (orbitGraph (pairClass σ _ _ hne)).neighborSet c.out =
      {(σ^t) c.out, (σ^(r-t)) c.out} := by
    ext b
    rw [SimpleGraph.mem_neighborSet, orbit_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨rfl, hk⟩⟩
      · exact Or.inl (by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm,
          pow_add, Equiv.Perm.mul_apply, hk])
      · right
        apply (phase_eq_iff c).mpr
        have e := hk.trans rev.symm
        rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add] at e
        exact (Nat.ModEq.refl t).add_right_cancel ((phase_eq_iff c).mp e)
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨r-t, Or.inr ⟨rfl, rev⟩⟩
  have eq : (σ^t) c.out = (σ^(r-t)) c.out ↔ 2*t = cycleLen c := by
    rw [phase_eq_iff, Nat.ModEq, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (show r-t < cycleLen c by unfold r; omega)]
    unfold r
    omega
  rw [cycleDegree, pair, Nat.card_coe_set_eq]
  split
  · next h => rw [eq.mpr h, Set.pair_eq_singleton, Set.ncard_singleton]
  · next h => exact Set.ncard_pair (mt eq.mp h)


/-- The weight of each phase is exactly the monomial for its graph. -/
theorem phase_degree_product (x : Cycles σ → R)
    (c d : Cycles σ) (i : Fin (slots c d)) :
    phaseWeight x c d i =
      ∏ a, x a ^ cycleDegree (orbitGraph (pairClass σ _ _ (slot_ne c d i))) a := by
  let v := (σ ^ offset c d i.val) d.out
  have hv : classOf σ v = d := by simp [v]
  have hu := classOf_out σ c
  have ne : c.out ≠ v := slot_ne c d i
  by_cases h : c = d
  · subst h
    rw [Finset.prod_eq_single c]
    · have ht : offset c c i.val < cycleLen c := by
        have hi := i.isLt
        simp [slots] at hi
        simp [offset]
        omega
      rw [within_degree c ht (slot_ne c c i)]
      simp [phaseWeight, offset]
    · intro a _ ha
      rw [away_degree _ a (by simpa using Ne.symm ha) (by simpa using Ne.symm ha), pow_zero]
    · simp
  · let g := (cycleLen c).gcd (cycleLen d)
    let o := pairClass σ _ _ ne
    have left : cycleDegree (orbitGraph o) c = cycleLen d/g := between_degree ne hu hv h
    have right : cycleDegree (orbitGraph o) d = cycleLen c/g := by
      rw [show o = pairClass σ v c.out ne.symm from pairClass_swap σ _ _ ne,
        between_degree ne.symm hv hu (Ne.symm h)]
      unfold g
      rw [Nat.gcd_comm]
    have atEach (a : Cycles σ) : x a ^ cycleDegree (orbitGraph o) a =
        (if d = a then x d ^ (cycleLen c/g) else 1) *
        (if c = a then x c ^ (cycleLen d/g) else 1) := by
      by_cases hc : c = a
      · subst a
        simp [left, Ne.symm h]
      by_cases hd : d = a
      · subst a
        simp [right, h]
      rw [away_degree ne a (by rw [hu]; exact hc) (by rw [hv]; exact hd),
        pow_zero, ite_eq_right hc, ite_eq_right hd, one_mul]
    change phaseWeight x c d i = ∏ a, x a ^ cycleDegree (orbitGraph o) a
    simp only [atEach, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ,
      ite_true, phaseWeight, h, ite_false]
    rfl

theorem orbit_degree_product (x : Cycles σ → R) (o : PairOrbit σ) :
    orbitWeight x o = ∏ a, x a ^ cycleDegree (orbitGraph o) a := by
  obtain ⟨⟨⟨c,d⟩,i⟩, rfl⟩ := (slotEquiv σ).surjective o
  rw [weight_slot]
  exact phase_degree_product x c d i

end GraphCounting.Wilf.Insertion
