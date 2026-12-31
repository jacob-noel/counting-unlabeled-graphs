module

public import GraphCounting.Wilf.DegreeDoubleGrid

/-! # The cost window on a partial join of cycles in §11.3

At a complete row tuple, replace each free cycle by its joined factor.
Only cycles still carrying an assigned side have a fixed offset.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Cost

open Finset Fourier LaurentPolynomial Coloring LocalDivision.Unrestricted
open scoped Classical

variable {A : Type} [CommRing A] {h n D L : ℕ} [Fact h.Prime] {z : A}
    {σ : Equiv.Perm (Fin n)} (g : Grid h A) (y : Tuple n (ZMod h))

def partialBase (fixed : Finset (Cycles σ)) (side : Cycles σ → Bool) :=
  ∑ c, if c ∈ fixed then base n (cycleLen c) (side c) else 0

def cycleFactor (z : A) (S : Finset ℕ) (fixed : Finset (Cycles σ)) (side : Cycles σ → Bool)
    (x : Cycles σ → ZMod h) (c : Cycles σ) (u v : A) :=
  if c ∈ fixed then
    series g z y (cycleLen c) (twoMarkers g side x u v c) *
      (g.normal * g.test (sideSet n S (side c)) (x c))
  else ∑ s ∈ S, weight g y z (cycleLen c) s * u^(cycleLen c * min s (n-1-s))

def cycleValue (z : A) (S : Finset ℕ) (fixed : Finset (Cycles σ)) (side : Cycles σ → Bool)
    (x : Cycles σ → ZMod h) (u v : A) :=
  kernelWeight g y * ∏ c, cycleFactor g y z S fixed side x c u v

private def choices {ι β : Type} [Fintype β] (fixed : Finset ι) (w : ι → β) (i : ι) :=
  if i ∈ fixed then {w i} else (univ : Finset β)

private theorem completions {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (fixed : Finset ι) (w : ι → β) :
    Fintype.piFinset (choices fixed w) =
      univ.filter (fun b : ι → β => ∀ c ∈ fixed, b c = w c) := by
  ext b
  simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => by by_cases e : i ∈ fixed <;> simp [choices, e]

theorem tag_cyclePrefix (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (pos : 0 < L) (char : (L : A) = 0) {S : Finset ℕ} (hs : ∀ s ∈ S, s < n)
    (fixed : Finset (Cycles σ)) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) :
    Tagged z (partialBase fixed side)
      (∑ b : Cycles σ → Bool with ∀ c ∈ fixed, b c = side c,
        ∑ j : Cycles σ → ZMod h with ∀ c ∈ fixed, j c = x c, Strip.rowEdge g z S b j y)
      (cycleValue g y z S fixed side x) := by
  let P (c : Cycles σ) := ∑ b ∈ choices fixed side c, ∑ j ∈ choices fixed x c,
    Strip.cycleEdge g z y S (cycleLen c) b j
  have localTag (c : Cycles σ) :
      Tagged z (if c ∈ fixed then base n (cycleLen c) (side c) else 0)
        (P c) (cycleFactor g y z S fixed side x c) := by
    unfold cycleFactor
    by_cases e : c ∈ fixed
    · simp only [P, e, choices, ite_true, sum_singleton]
      exact tag_cycleEdge g y hz wide pos char (cycleLen_pos c) S (side c) (x c)
    · simp only [P, e, choices, ite_false, Strip.join_one]
      exact tag_joined g y hz wide hn pos char hs (cycleLen_pos c)
  have t := (Tagged.const z (kernelWeight g y)).mul (Tagged.prod univ
    (P := P) (F := cycleFactor g y z S fixed side x)
    (η := fun c => if c ∈ fixed then base n (cycleLen c) (side c) else 0) (fun c _ => localTag c))
  rw [Nat.zero_add] at t
  rw [← completions fixed side, ← completions fixed x]
  simp only [Strip.rowEdge, ← mul_sum]
  unfold P at t
  rw [prod_univ_sum (choices fixed side)] at t
  simp_rw [prod_univ_sum (choices fixed x)] at t
  exact t

/-- Product evaluation on the two grids gives every partial cycle join,
with the cutoff applied to each completed edge. -/
theorem doubleMean_cycles (hz : z^(D+1) = 0) (wide : D < h) (hn : n < h)
    (pos : 0 < L) (char : (L : A) = 0) {S : Finset ℕ} (hs : ∀ s ∈ S, s < n)
    (fixed : Finset (Cycles σ)) (side : Cycles σ → Bool) (x : Cycles σ → ZMod h) (limit : ℕ) :
    doubleMean g (partialBase fixed side) limit (cycleValue g y z S fixed side x) =
      ∑ b : Cycles σ → Bool with ∀ c ∈ fixed, b c = side c,
        ∑ j : Cycles σ → ZMod h with ∀ c ∈ fixed, j c = x c,
          costSum limit (Strip.rowEdge g z S b j y) := by
  rw [(tag_cyclePrefix g y hz wide hn pos char hs fixed side x).project g limit hz wide]
  simp only [map_sum]

end GraphCounting.Wilf.Insertion.Cost
