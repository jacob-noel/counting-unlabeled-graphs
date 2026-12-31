module

public import GraphCounting.Wilf.DegreeSpace

/-! # Space for the signed copies in the degree network

The factor for a pattern occurs once. Reversing a tree changes the
sign of its numerator but leaves the space bound invariant.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open LocalDivision LocalDivision.Unrestricted Finset Fourier
open scoped Classical

variable {n k h r : ℕ} [Fact h.Prime] {S : Finset ℕ}
    (hk : 0 < k) (mid : 2*k ≤ n-1) (wide : degreeCap n + 2*n < h)
    (hs : ∀ d ∈ S, d < n) (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)

omit [Fact h.Prime] in
include hk mid wide in
private theorem letters_bound :
    Fintype.card (Letter (blockSize n k)) ≤ h^2 := by
  have hn : 3 ≤ n := by omega
  have lim : blockSize n k ≤ n :=
    max_le (by omega) (Nat.findGreatest_le _)
  rw [Fintype.card_sum, Fintype.card_option,Fintype.card_option,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have e := Nat.mul_le_mul lim lim
  have p : n+1 ≤ h := by omega
  nlinarith [Nat.mul_le_mul p p]

include hk mid in
theorem node_bounds (ok : fits n k r) :
    let G := network (show 0 < n by omega) (lt_of_lt_of_le (by decide : 0 < 2) (block_lower (n := n) (k := k)))
      wide hs bound
    Fintype.card G.Node ≤ 5 * (h^2 * states n h r) ∧
      ∀ v, |G.excess v| ≤ (↑(h^2 : ℕ) : ℤ) * G.L := by
  let hn : n < h := by omega
  let pos : 0 < n := by omega
  let ha : 0 < blockSize n k := lt_of_lt_of_le (by decide : 0 < 2) block_lower
  let f := fun u : Base n h => ((project n.factorial h u).val : ℤ)
  have f0 : f 0 = 0 := by simp [f]
  let : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
  have fr (u) : 0 ≤ f u ∧ f u ≤ n.factorial :=
    ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (ZMod.val_lt _).le⟩
  have sizes := ranges hn hk mid ok
  have ch : h ≤ h^2 := by rw [sq]; exact Nat.le_mul_self _
  have cx : 2*h ≤ h^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have point : Fintype.card (ZMod h) ≤ h^2 := (ZMod.card _).trans_le ch
  have grid := ((gridTree pos (blockSize n k) k h).tree
    (choose_grid _ _ S hn hs)).space sizes.input sizes.both (by omega) point f0 fr
  have patterns := ((patternTree n ha k h).tree
    (join_patterns _ _ S hn)).space sizes.empty sizes.both (by unfold degreeCap at wide; omega)
      (letters_bound hk mid wide) f0 fr
  have rows := ((determinantTree n h).tree
    (choose_rows k S hn wide)).space sizes.empty sizes.rows (by omega) point f0 fr
  have cycles := ((cycleTree pos h).tree
    (join_cycles k S hn)).space sizes.columns sizes.rows (C := h^2) (by omega)
      (by rw [Fintype.card_prod,Fintype.card_bool,ZMod.card]; exact cx) f0 fr
  have types := ((columnWords pos (ZMod h)).tree
    (join_types k S hn wide hs bound)).space sizes.tuple sizes.columns (C := h^2) (by omega)
      (by rw [Fintype.card_fin]; omega) f0 fr
  have joined := grid.connect (patterns.reverse.connect
    (rows.connect (cycles.reverse.connect types.reverse)))
  constructor
  · exact joined.vertices.trans (by omega)
  · intro v
    unfold network
    erw [Stage.network_excess]
    exact joined.excess v

include hk mid in
theorem copy_bound (ok : fits n k r) :
    let G := network (show 0 < n by omega) (lt_of_lt_of_le (by decide : 0 < 2)
      (block_lower (n := n) (k := k))) wide hs bound
    Fintype.card G.Copy ≤ 5 * (h^2 * states n h r) * h^2 := by
  obtain ⟨nodes,excess⟩ := node_bounds hk mid wide hs bound ok
  exact Network.copies _ nodes excess

def overhead (n h : ℕ) := 3 + h.size * (4*n+5)

include hk mid in
theorem copy_bits (ok : fits n k r) :
    let G := network (show 0 < n by omega) (lt_of_lt_of_le (by decide : 0 < 2)
      (block_lower (n := n) (k := k))) wide hs bound
    Fintype.card G.Copy ≤ 2 ^ (overhead n h + r) := by
  refine (copy_bound hk mid wide hs bound ok).trans ?_
  rw [states, overhead, pow_add (2 : ℕ), pow_add (2 : ℕ), pow_mul (2 : ℕ)]
  have eq : 5 * (h^2 * (h^(4*n+1) * 2^r)) * h^2 = 5 * h^(4*n+5) * 2^r := by
    rw [show 4*n+5 = 4*n+1+4 by omega,pow_add]
    ring
  rw [eq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_left (Nat.lt_size_self h).le _))

omit [Fact h.Prime] in
theorem overhead_bound (pos : 0 < n) (limit : h ≤ 2*(degreeCap n + 2*n)) :
    overhead n h ≤ 30*n*(n.size+1) := by
  have hh := (le_max_left h (n+1)).trans (grid_bound pos limit)
  have bits := (Nat.size_le_size hh).trans (Nat.size_mul_le (4*n) n)
  have four : Nat.size 4 = 3 := by decide
  have field : h.size ≤ 3*(n.size+1) := by
    have := Nat.size_mul_le 4 n
    omega
  unfold overhead
  nlinarith [Nat.mul_le_mul field (show 4*n+5 ≤ 9*n by omega)]

end GraphCounting.Wilf.Insertion.Strip.Table
