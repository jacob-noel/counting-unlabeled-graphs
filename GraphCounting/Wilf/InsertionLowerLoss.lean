module

public import GraphCounting.Wilf.InsertionLowerGrowth

/-! # The loss from reserving the initial rows (§12.3)

The middle graph has m edges. We sum the losses in its two incidence
counts separately, then apply the same scale factor to both arguments
of the entropy. This also covers an odd product nk.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Lower

open Real Finset Strip

/-- The data from §12.1 used in the entropy bound. The load is the number
of prescribed neighbours of a middle vertex outside the middle graph. -/
structure Middle (n k s T m : ℕ) (load : Fin T → ℕ) : Prop where
  order : n = s + T + 1
  positive : 0 < k
  mid : 2*k ≤ n-1
  room : k < T
  bound : ∀ i, load i ≤ (s*k+n)/T + 1
  total : (∑ i, (k - load i)) = 2*m

namespace Middle

variable {n k s T m : ℕ} {load : Fin T → ℕ} (p : Middle n k s T m load)

include p

private theorem twice_edges : 2*m ≤ T*k := by
  rw [← p.total]
  simpa using sum_le_sum (s := univ) (fun i _ => Nat.sub_le k (load i))

theorem edge_limit : m ≤ T.choose 2 := by
  have h := p.twice_edges.trans (Nat.mul_le_mul_left T (show k ≤ T-1 by have := p.room; omega))
  rw [← Nat.two_mul_choose_two] at h
  omega

/-- The prescribed neighbours use at most sk+n+T incidences. -/
theorem neighbours : n*k ≤ 2*m + (4*s*k + 6*n) := by
  have h : T*k ≤ 2*m + T*((s*k+n)/T + 1) := by
    have le (i : Fin T) (_ : i ∈ univ) : k ≤ k - load i + ((s*k+n)/T + 1) := by
      have := p.bound i
      omega
    simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_add, p.total] using sum_le_sum le
  rw [Nat.mul_succ] at h
  have hT := p.order
  have hk := p.room
  nlinarith only [h, Nat.mul_div_le (s*k+n) T, hT, hk,
    congrArg (· * k) hT, Nat.zero_le (s*k), Nat.zero_le s]

/-- Each remaining vertex has lost at most s+1 nonneighbours. -/
theorem nonneighbours :
    n*(n-1-k) ≤ 2*(T.choose 2-m) + 4*(s+1)*(n-1-k) := by
  have size := p.order
  have hk := p.positive
  have mid := p.mid
  have room := p.room
  have eq : n-1-k = T-1-k + (s+1) := by omega
  have avg : T*(T-1-k) ≤ 2*(T.choose 2-m) := by
    rw [Nat.mul_sub, ← Nat.two_mul_choose_two T, Nat.mul_sub]
    exact Nat.sub_le_sub_left p.twice_edges _
  have le : T ≤ 3*(n-1-k) := by omega
  calc
    n*(n-1-k) = T*(T-1-k) + T*(s+1) + (s+1)*(n-1-k) := by
      nth_rw 1 [size]
      rw [show s+T+1 = T+(s+1) by omega, add_mul, ← mul_add, ← eq]
    _ ≤ 2*(T.choose 2-m) + 3*(n-1-k)*(s+1) + (s+1)*(n-1-k) :=
      Nat.add_le_add_right (Nat.add_le_add avg (Nat.mul_le_mul_right _ le)) _
    _ = _ := by ring

/-- A common bound on the fraction lost, 4s/n + 6/k. -/
def loss (n k s : ℕ) : ℝ := (4*s*k + 6*n : ℝ)/(n*k)

theorem retained :
    (1 - loss n k s) * halfCost n k ≤ m ∧
      (1 - loss n k s) * ((n.choose 2:ℝ) - halfCost n k) ≤ (↑(T.choose 2-m):ℝ) := by
  have hk := p.positive
  have hn := p.order
  have pos : 0 < n := by omega
  have kn : k ≤ n := by have := p.room; omega
  have comp : n*(n-1-k)*k ≤ 2*(T.choose 2-m)*k + (4*s*k + 6*n)*(n-1-k) := by
    have h : 4*(s+1)*k ≤ 4*s*k + 6*n := by nlinarith
    nlinarith only [Nat.mul_le_mul_right k p.nonneighbours, Nat.mul_le_mul_right (n-1-k) h]
  have a : (n:ℝ)*k ≤ 2*m + (4*s*k + 6*n) := by exact_mod_cast p.neighbours
  have b : (n:ℝ)*(↑(n-1-k):ℝ)*k ≤ 2*(↑(T.choose 2-m):ℝ)*k + (4*s*k + 6*n)*(↑(n-1-k):ℝ) :=
    by exact_mod_cast comp
  rw [half_complement p.mid, halfCost, loss]
  constructor <;> field_simp <;> linarith only [a,b]

theorem entropy_retained :
    (1 - loss n k s) * reference n k ≤ entropy m (↑(T.choose 2-m):ℝ) := by
  have hk := p.positive
  have hn := p.order
  have mid := p.mid
  rcases lt_or_ge 0 (1 - loss n k s) with h | h
  · have pos : 0 < n := by omega
    have hx : 0 < halfCost n k := by unfold halfCost; positivity
    have hy : 0 < (n.choose 2:ℝ) - halfCost n k := by
      have : 0 < n-1-k := by omega
      rw [half_complement mid]; positivity
    rw [reference, ← entropy_scale h]
    exact entropy_mono (mul_pos h hx) (mul_pos h hy) p.retained.1 p.retained.2
  · have nonneg : 0 ≤ reference n k :=
      le_trans (by positivity) (reference_bounds hk mid).1
    refine (mul_nonpos_of_nonpos_of_nonneg h nonneg).trans ?_
    refine le_trans ?_ (binomial m (T.choose 2-m)).1
    apply div_nonneg _ (by positivity)
    apply log_nonneg
    exact_mod_cast Nat.choose_pos (show m ≤ m+(T.choose 2-m) by omega)

theorem loss_bound (budget : s*k*height n k ≤ 15*n*n.size) :
    loss n k s * reference n k ≤ 264*n*n.size := by
  have hk := p.positive
  have mid := p.mid
  have hn : 2 ≤ n := by omega
  have pos : 0 < n := by omega
  have rate : (s:ℝ)*k*height n k ≤ 15*n*n.size := by exact_mod_cast budget
  have bound : (n:ℝ)*height n k ≤ n*n.size := by
    exact_mod_cast Nat.mul_le_mul_left n (height_le hn k)
  calc
    _ ≤ loss n k s * (4*n*k*height n k) :=
      mul_le_mul_of_nonneg_left (reference_bounds hk mid).2 (by unfold loss; positivity)
    _ = (4*s*k + 6*n : ℝ) * (4*height n k) := by unfold loss; field_simp
    _ ≤ 264*n*n.size := by linarith only [rate,bound]

/-- Equation (12.2), with an explicit constant in the loss of O(n log n). -/
theorem floor_lower (budget : s*k*height n k ≤ 15*n*n.size) :
    reference n k ≤ (width T m:ℝ) + 267*n*n.size := by
  have order := p.order
  have pos : 0 < n := by omega
  have bits := Nat.size_pos.mpr pos
  have nsize : (n.size:ℝ) ≤ n*n.size := by exact_mod_cast Nat.le_mul_of_pos_left _ pos
  have one : (1:ℝ) ≤ n.size := by exact_mod_cast bits
  have h := p.entropy_retained.trans (floor_loss pos (by omega) p.edge_limit)
  linarith only [h, p.loss_bound budget, one, nsize]

/-- The test in §12.3 succeeds uniformly for any overhead of at most
C·n·size(n) bits. The threshold depends on C alone. -/
theorem fits_eventually {C w : ℕ} (budget : s*k*height n k ≤ 15*n*n.size)
    (overhead : w ≤ C*n*n.size) (large : (12*(24*(C+279)))^2 ≤ k) :
    w ≤ width T m ∧ fits n k (width T m - w) := by
  have hk := p.positive
  have mid := p.mid
  have hn : 0 < n := by omega
  have growth := uniform_growth (C := 24*(C+279)) (by omega) large mid
  push_cast at growth
  have low := p.floor_lower budget
  have cost : (w:ℝ) ≤ C*n*n.size := by exact_mod_cast overhead
  have base : (n:ℝ) ≤ n*n.size := by exact_mod_cast Nat.le_mul_of_pos_right n (Nat.size_pos.mpr hn)
  have enough : 12*n + theta*reference n k ≤ (width T m:ℝ) - w := by
    unfold theta
    linarith only [growth, low, cost, base]
  have bound : w ≤ width T m := by
    have pos : 0 ≤ reference n k := le_trans (by positivity) (reference_bounds hk mid).1
    have nonneg : 0 ≤ 12*n + theta*reference n k := by unfold theta; positivity
    exact_mod_cast sub_nonneg.mp (nonneg.trans enough)
  refine ⟨bound, (fits_iff hk mid _).mpr ?_⟩
  rw [← Real.rpow_natCast, Nat.cast_sub bound]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) enough

end Middle

end GraphCounting.Wilf.Insertion.Lower
