module

public import GraphCounting.Wilf.IncidenceBatch
public import GraphCounting.Wilf.RunReduction

/-! # Quantitative form of the nonadaptive graph reduction

The alphabet fixes r once and for all. For every input a single cutoff
is taken over the actual list of capped requests. The ensuing graph
queries are consecutive and have order at most C(r) d^(2448r²+4896r+1632)
for d active primes.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open PrimeSearch Turing Turing.MultiTapeTM ComputableInPolyTime

variable {size f : ℕ → ℕ}

def classes (h : Presentation size f) := @Fintype.card h.Label h.finiteLabels

theorem capped_batch (h : Presentation size f)
    (hs : ComputableInPolyTime size encUnary encUnary) (hp : ∀ n, 0 < size n) :
    Bounded encUnary (fun _ => True) (fun n => capBound (classes h) (size n)) f := by
  let := h.finiteLabels
  let := h.orderLabels
  let := h.finiteIndices
  obtain ⟨rows, bound⟩ := incidence_batch h.what hs hp h.time
  exact ⟨divideFactorial hs h.count rows, bound⟩

/-- The actual list sent to the graph oracle. The final clause gives the
single-split bound when one period and cap bound every request. -/
def Interval (r d : ℕ) (l : List ℕ) : Prop :=
  ∃ J, 1 ≤ J ∧ J ≤ capBound r d ∧ l = Capped.orders J ∧
    l.length = 2*J+1 ∧ (∀ N ∈ l, N ≤ graphBound r d) ∧
    ∀ M K : ℕ, 0 < M → 0 < K → J ≤ Capped.lastOrder M (M*K) →
      ∀ N ∈ l, N ≤ 1026^3 * M^6 * K^4

theorem graph_batch (h : Presentation size f)
    (hs : ComputableInPolyTime size encUnary encUnary) (hp : ∀ n, 0 < size n) :
    ∃ b : Batch encUnary encUnary f u, ∀ n, Interval (classes h) (size n) (b.queries n) := by
  obtain ⟨batch, bound⟩ := capped_batch h hs hp
  refine ⟨Capped.graphBatch batch, fun n => ?_⟩
  rw [Capped.graphBatch_queries]
  let J := Capped.cutoff (batch.queries n)
  have hJ := bound n trivial
  refine ⟨J, Capped.cutoff_pos _, Capped.cutoff_le (capBound_pos _ (hp n)) hJ,
    rfl, Capped.length_orders _, ?_, ?_⟩
  · intro N hN
    exact (Capped.mem_orders.mp hN).2.trans (common_interval (hp n) hJ)
  · intro M K hm hk bound N hN
    exact (Capped.mem_orders.mp hN).2.trans (single_split (Capped.cutoff_pos _) hm hk bound)

/-- The input exponent when d = c m and m ≤ a ℓ^ξ. The constant
depends only on the alphabet and the coefficient a of the side bound. -/
theorem Interval.side {r a ℓ ξ m c : ℕ} {l : List ℕ}
    (h : Interval r (c*m) l) (hr : 0 < r) (hℓ : 0 < ℓ) (hm : m ≤ a*ℓ^ξ) :
    ∀ N ∈ l, N ≤ graphConstant r * (c*a)^(graphDegree r) * ℓ^(8976*ξ*r^2) := by
  obtain ⟨_, _, _, _, _, bound, _⟩ := h
  have hd : c*m ≤ (c*a)*ℓ^ξ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hm
  intro N hN
  apply ((bound N hN).trans (input_bound hd)).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hℓ
  rw [mul_comm 8976 ξ, mul_assoc]
  exact Nat.mul_le_mul_left _ (degree_le hr)

end GraphCounting.Wilf.Query
