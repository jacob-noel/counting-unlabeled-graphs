module

public import GraphCounting.Wilf.DegreeCopyWidth
public import GraphCounting.Wilf.DegreeReserveInjection
public import GraphCounting.Wilf.InsertionUpperLimit

/-! # The signed calculation and the floor reservation at one order

The network is the one computed in Table 11.1. The inverse below uses
the reflected graph, the binomial rank and a check of the full address.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees

open Insertion Strip Lower LocalDivision Cslib.BitString
open scoped Classical

variable {n k s T d m h : ℕ} {S : Finset ℕ}
    (p : Layout.Params n s T (blockSize n k) k d)
    (hk : k ∈ S) (hd : d ∈ S)
    (bound : ∀ r ∈ S, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ (blockSize n k).factorial ^ (s/blockSize n k * (k/2)))
    (size : ∑ i, Layout.beta n s T k d i = 2*m)

def reserveBits : Word (width T m) ↪ Upper.Floor n (blockSize n k) k S :=
  (middleGraphs (p.middle_data size).edge_limit).trans
    (Reserve.injection p hk hd bound capacity size)

def readBits (z : Upper.Floor n (blockSize n k) k S) : Option (Word (width T m)) := do
  let G ← Reserve.inverse p hk hd bound capacity size z
  let i := Binomial.rankGraph T (Reflection.Machine.board G.val)
  if lt : i < 2^width T m then
    let w := (equivFin (width T m)).symm ⟨i,lt⟩
    if reserveBits p hk hd bound capacity size w = z then some w else none
  else none

theorem readBits_reserve (w : Word (width T m)) :
    readBits p hk hd bound capacity size (reserveBits p hk hd bound capacity size w) =
      some w := by
  let g := middleGraphs (p.middle_data size).edge_limit w
  rw [readBits, show reserveBits p hk hd bound capacity size w =
    Reserve.injection p hk hd bound capacity size g from rfl, Reserve.inverse_injection]
  simp only [g, Option.bind_eq_bind, Option.bind_some, middleGraphs_read,
    binaryValue_reverse_ofFn, Fin.isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]
  exact ite_eq_left rfl

theorem readBits_eq (z : Upper.Floor n (blockSize n k) k S) (w : Word (width T m)) :
    readBits p hk hd bound capacity size z = some w ↔ reserveBits p hk hd bound capacity size w = z := by
  constructor
  · rw [readBits]
    cases Reserve.inverse p hk hd bound capacity size z with
    | none => simp
    | some g =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · split
        next e => exact fun sel => (Option.some.inj sel) ▸ e
        next => simp
      · simp
  · rintro rfl
    exact readBits_reserve _ _ _ _ _ _ _

/-- Finite conclusion of §§11–12 before the uniform machine condition.
The same b bounds the copies and supplies every word to the reservation. -/
structure Window (G : Network) (R : ℕ) where
  b : ℕ
  reserve : Word b ↪ G.Position
  read : G.Position → Option (Word b)
  image : ∀ z w, read z = some w ↔ reserve w = z
  space : Fintype.card G.Copy ≤ 2^b
  total : ∑ i, G.weight i = G.L * R

namespace Window

variable {G : Network} {R : ℕ} (W : Window G R)

include W

theorem signed : (R : ℤ) = Fintype.card G.Position + ∑ c : G.Copy, G.sign c :=
  G.count_positions W.total

theorem compare : Fintype.card G.Copy ≤ Fintype.card G.Position ∧ Fintype.card G.Position ≤ R := by
  have le := Fintype.card_le_of_injective _ W.reserve.injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at le
  exact ⟨W.space.trans le,G.floor_le W.total⟩

end Window

variable [Fact h.Prime] (hs : ∀ d ∈ S, d < n) (mid : 2*k ≤ n-1)
    (large : cutoff ≤ k) (wide : Fourier.degreeCap n + 2*n < h)
    (limit : h ≤ 2*(Fourier.degreeCap n + 2*n))

/-- The full logarithmic comparison in Proposition 12.2. -/
def LogBounds (n k b J R : ℕ) : Prop :=
  reference n k ≤ (b:ℝ) + 267*n*n.size ∧
  (b:ℝ) ≤ Real.log J / Real.log 2 ∧ Real.log J / Real.log 2 ≤ Real.log R / Real.log 2 ∧
  Real.log R / Real.log 2 ≤ reference n k - Real.log n.factorial / Real.log 2 + n +
    Upper.correction k / Real.log 2

include hk hd mid large limit in
theorem large_window_with_width (last : d ≤ (n-1)/2 → d ≤ k) (parity : Even ((n-1)*k+d)) :
    ∃ (pos : 0 < n) (W : Window (Table.network pos
      (lt_of_lt_of_le (by decide : 0 < 2) (block_lower (n := n) (k := k))) wide hs bound)
      (count n (· ∈ S))), W.b = copyWidth n k d ∧
      LogBounds n k W.b (Fintype.card (Upper.Floor n (blockSize n k) k S))
        (count n (· ∈ S)) := by
  let a := blockSize n k
  let s := Reserve.rows n a k
  let T := n-1-s
  have big : 130^2 ≤ k := le_trans (by decide : 130^2 ≤ cutoff) large
  obtain ⟨params,room⟩ := Reserve.layout big mid (hs d hd) last parity
  obtain ⟨m,sz⟩ := params.even
  obtain ⟨le,ok⟩ := params.grid_fits sz rfl limit large
  have copies := Table.copy_bits (by omega : 0 < k) mid wide hs bound ok
  rw [Nat.add_sub_of_le le] at copies
  let reserve := reserveBits params hk hd bound room sz
  have enough := Fintype.card_le_of_injective _ reserve.injective
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at enough
  have budget := (Reserve.selected big mid).2.2
  refine ⟨by omega, ⟨width T m, reserve, readBits params hk hd bound room sz,
    readBits_eq params hk hd bound room sz, copies, Table.total a k S bound⟩,
    (copyWidth_eq sz).symm, (params.middle_data sz).floor_lower budget,
    Upper.log_positions (by omega) mid bound enough⟩

include hk hd mid large limit in
theorem large_window (last : d ≤ (n-1)/2 → d ≤ k) (parity : Even ((n-1)*k+d)) :
    ∃ (pos : 0 < n) (W : Window (Table.network pos
      (lt_of_lt_of_le (by decide : 0 < 2) (block_lower (n := n) (k := k))) wide hs bound)
      (count n (· ∈ S))), LogBounds n k W.b (Fintype.card (Upper.Floor n (blockSize n k) k S))
        (count n (· ∈ S)) := by
  obtain ⟨pos,W,_,bounds⟩ := large_window_with_width hk hd bound hs mid large wide limit last parity
  exact ⟨pos,W,bounds⟩

end GraphCounting.Wilf.Degrees
