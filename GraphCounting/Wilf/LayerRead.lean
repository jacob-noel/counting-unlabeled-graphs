module

public import GraphCounting.Wilf.LayerCheckTime
public import GraphCounting.Wilf.IncidenceWithin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Reading incidences directly from cell coordinates

The selected groups may contain arbitrary fixed unions of labels.
The formulas use the unary prime scale, part sums and the upper
triangle. The support sets appear only in the correctness proofs.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [LinearOrder ι]

/-- The smaller layer has order `j`. -/
def readContain (n j : ℕ) (I J : Finset ι) (S : ι → ℕ) (A : ι × ι → ℕ) : ℕ :=
  unionCross I J S A / P n ^ j

/-- The selected classes belong to the pair layer. -/
def readOverlap (n : ℕ) (I : Finset ι) (A : ι × ι → ℕ) : ℕ :=
  unionG I A / P n

section Correctness

variable [Fintype ι] {n j k : ℕ} {A : ι × ι → ℕ} {S K : ι → ℕ} {f : ι → Multiset ℕ}
  (hn : 0 < n) (ha : ∀ a ∈ triangle ι, entry f a = A a)
  {I J : Finset ι} {U V : Finset (Finset ℕ)}

include hn ha

theorem readContain_eq (hf : f ∈ tuples S K) (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ 3)
    (hu : U ⊆ (active n).toFinset.powersetCard j)
    (hv : V ⊆ (active n).toFinset.powersetCard k)
    (hi : ∑ i ∈ I, f i = supportProducts U) (hJ : ∑ i ∈ J, f i = supportProducts V) :
    readContain n j I J S A = ((U ×ˢ V).filter fun z => z.1 ⊆ z.2).card := by
  rw [readContain, unionCross_of_tuples ha hf, hi, hJ, read_containment hn hj hjk hk hu hv]

theorem readContain_vertex {W : Finset ℕ} (hf : f ∈ tuples S K) (hk : k ≤ 3)
    (hw : W ⊆ (active n).toFinset) (hv : V ⊆ (active n).toFinset.powersetCard k)
    (hi : ∑ i ∈ I, f i = W.val) (hJ : ∑ i ∈ J, f i = supportProducts V) :
    readContain n 1 I J S A = ((W ×ˢ V).filter fun z => z.1 ∈ z.2).card := by
  rw [readContain, unionCross_of_tuples ha hf, hi, hJ, pow_one, read_membership hn hk hw hv]

theorem readOverlap_eq (hu : U ⊆ (active n).toFinset.powersetCard 2)
    (hi : ∑ i ∈ I, f i = supportProducts U) :
    readOverlap n I A = ((comparisonsWithin U).filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  rw [readOverlap, unionG_eq ha, hi, read_intersections hn hu]

theorem twice_readOverlap_eq (hu : U ⊆ (active n).toFinset.powersetCard 2)
    (hi : ∑ i ∈ I, f i = supportProducts U) :
    2 * readOverlap n I A = (U.offDiag.filter fun z => (z.1 ∩ z.2).Nonempty).card := by
  rw [readOverlap, unionG_eq ha, hi, twice_read_intersections hn hu]

end Correctness

section Time

variable [Fintype ι] {Y : Type} {src : Y ↪ List Bool}
  {n : Y → ℕ} {A : Y → ι × ι → ℕ} {S : Y → ι → ℕ}
  (hn : ComputableInPolyTime n src encUnary)
  (ha : ∀ a ∈ triangle ι, ComputableInPolyTime (fun y => A y a) src encUnary)

include hn ha

theorem readContain_poly (hs : ∀ i, ComputableInPolyTime (fun y => S y i) src encUnary)
    (j : ℕ) (I J : Finset ι) :
    ComputableInPolyTime (fun y => readContain (n y) j I J (S y) (A y)) src encUnary :=
  unary_div' (unionCross_poly ha hs I J) ((unary_pow j).comp (P_poly hn))

theorem readOverlap_poly (I : Finset ι) :
    ComputableInPolyTime (fun y => readOverlap (n y) I (A y)) src encUnary :=
  unary_div' (unionG_poly ha I) (P_poly hn)

end Time
end GraphCounting.Wilf.PrimeSearch
