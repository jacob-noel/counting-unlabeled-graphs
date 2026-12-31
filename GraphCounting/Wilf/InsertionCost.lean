module

public import GraphCounting.Wilf.InsertionMarked
public import GraphCounting.Wilf.AllowedDegrees

/-! # Counting marks at the two ends of a pair

The Boolean value true designates the high side. We count the marks
before imposing degree conditions. In a fixed graph a choice of sides
on the cycles gives a single summand for each cycle.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Cost

open scoped Classical
open Finset

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {G : SimpleGraph (Fin n)}

/-- At one end of a pair, a low vertex marks edges and a high vertex marks nonedges. -/
def mark (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (v w : Fin n) : ℕ :=
  if (if side v then Gᶜ else G).Adj v w then 1 else 0

def total (G : SimpleGraph (Fin n)) (side : Fin n → Bool) :=
  ∑ v, ∑ w, mark G side v w

theorem pair_cost (side : Fin n → Bool) {v w : Fin n} (ne : v ≠ w) :
    mark G side v w + mark G side w v =
      if side v = side w then (if G.Adj v w ↔ side v = false then 2 else 0) else 1 := by
  have rev : G.Adj w v ↔ G.Adj v w := G.adj_comm w v
  cases hv : side v <;> cases hw : side w <;> by_cases e : G.Adj v w <;>
    simp [mark, hv, hw, SimpleGraph.compl_adj, ne, Ne.symm ne, rev, e]

/-- Number of marks at a vertex of degree s on the given side. -/
def charge (n : ℕ) (b : Bool) (s : ℕ) := if b then n-1-s else s

private theorem count_adj (G : SimpleGraph (Fin n)) (v : Fin n) :
    (∑ w, if G.Adj v w then 1 else 0) = G.degree v := by
  rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype (G.Adj v)]
  exact G.card_neighborSet_eq_degree v

theorem at_vertex (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (v : Fin n) :
    (∑ w, mark G side v w) = charge n (side v) (G.degree v) := by
  simp only [mark, count_adj]
  cases h : side v <;> simp [charge, SimpleGraph.degree_compl]

/-- Equation (11.1). -/
theorem split (G : SimpleGraph (Fin n)) (side : Fin n → Bool) :
    total G side =
      (∑ v with side v = false, G.degree v) +
      ∑ v with side v = true, (n-1-G.degree v) := by
  rw [total, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [at_vertex]
  cases side v <;> simp [charge]

def high (n s : ℕ) := decide ((n-1)/2 < s)

theorem charge_high (n s : ℕ) :
    charge n (high n s) s = min s (n-1-s) := by
  simp only [charge, high, decide_eq_true_eq]
  split <;> omega

def sideSet (n : ℕ) (S : Finset ℕ) (b : Bool) :=
  S.filter (fun s => high n s = b)

theorem unique_side {S : Finset ℕ} (pass : Degrees.Passes (· ∈ S) G) :
    ∃! side : Fin n → Bool, ∀ v, G.degree v ∈ sideSet n S (side v) := by
  refine ⟨fun v => high n (G.degree v), fun v => mem_filter.mpr ⟨pass v,rfl⟩, ?_⟩
  exact fun _ h => funext fun v => (mem_filter.mp (h v)).2.symm

theorem cutoff {S : Finset ℕ} {k : ℕ} (bound : ∀ s ∈ S, min s (n-1-s) ≤ k)
    (side : Fin n → Bool) (pass : ∀ v, G.degree v ∈ sideSet n S (side v)) :
    total G side ≤ n*k := by
  calc
    total G side ≤ ∑ _ : Fin n, k := by
      refine sum_le_sum fun v _ => ?_
      obtain ⟨hs,eq⟩ := mem_filter.mp (pass v)
      rw [at_vertex, ← eq, charge_high]
      exact bound _ hs
    _ = n*k := by simp

theorem degree_at {c : Cycles σ} (fixed : Fixes σ G) {v : Fin n} (hc : classOf σ v = c) :
    cycleDegree G c = G.degree v := by
  rw [cycleDegree_eq fixed hc, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem degree_lt (G : SimpleGraph (Fin n)) (c : Cycles σ) : cycleDegree G c < n := by
  rw [cycleDegree, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  simpa using G.degree_lt_card_verts c.out

/-- The same cost grouped by vertex cycles. -/
theorem by_cycle (fixed : Fixes σ G) (side : Cycles σ → Bool) :
    total G (side ∘ classOf σ) =
      ∑ c, cycleLen c * charge n (side c) (cycleDegree G c) := by
  rw [total, ← sum_fiberwise univ (classOf σ)]
  refine sum_congr rfl fun c _ => ?_
  have eq : (univ.filter fun v => classOf σ v = c) = vertices c := by ext; simp
  rw [eq, cycleLen, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  have mem := (mem_vertices c v).mp hv
  rw [at_vertex, Function.comp_apply, mem, degree_at fixed mem]

/-- The side and degree test can be imposed once per cycle. -/
theorem cycle_passes (fixed : Fixes σ G) (side : Cycles σ → Bool) (S : Finset ℕ) :
    (∀ c, cycleDegree G c ∈ sideSet n S (side c)) ↔
      (∀ v, G.degree v ∈ sideSet n S (side (classOf σ v))) := by
  constructor
  · intro h v
    rw [← degree_at fixed (rfl : classOf σ v = _)]
    exact h _
  · intro h c
    rw [degree_at fixed (classOf_out σ c)]
    simpa using h c.out

theorem cycle_unique {S : Finset ℕ} (fixed : Fixes σ G)
    (pass : Degrees.Passes (· ∈ S) G) :
    ∃! side : Cycles σ → Bool, ∀ c, cycleDegree G c ∈ sideSet n S (side c) := by
  refine ⟨fun c => high n (cycleDegree G c), fun c => mem_filter.mpr ⟨?_,rfl⟩, ?_⟩
  · rw [degree_at fixed (classOf_out σ c)]
    exact pass _
  · exact fun _ h => funext fun c => (mem_filter.mp (h c)).2.symm

/-- Including the cost cutoff in the split leaves exactly the allowed graphs. -/
theorem sum_sides {S : Finset ℕ} {k : ℕ} (bound : ∀ s ∈ S, min s (n-1-s) ≤ k)
    (fixed : Fixes σ G) :
    (∑ side : Cycles σ → Bool,
      if total G (side ∘ classOf σ) ≤ n*k ∧
        ∀ c, cycleDegree G c ∈ sideSet n S (side c) then 1 else 0) =
      if Degrees.Passes (· ∈ S) G then 1 else 0 := by
  split
  · next h =>
    obtain ⟨side,pass,uniq⟩ := cycle_unique fixed h
    rw [sum_eq_single side]
    · exact ite_eq_left ⟨cutoff bound _ ((cycle_passes fixed _ S).mp pass), pass⟩
    · exact fun _ _ ne => ite_eq_right fun p => ne (uniq _ p.2)
    · simp
  · next h =>
    exact sum_eq_zero fun side _ => ite_eq_right fun p =>
      h fun v => (mem_filter.mp ((cycle_passes fixed side S).mp p.2 v)).1

end GraphCounting.Wilf.Insertion.Cost
