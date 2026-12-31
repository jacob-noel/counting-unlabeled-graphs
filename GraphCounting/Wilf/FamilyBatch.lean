module

public import GraphCounting.Wilf.LabelFamilies
public import GraphCounting.Wilf.LayerCount

/-!
# Counting by a fixed collection of statistics of labelled supports

A statistic names its layers and groups of labels. The observable count
is defined on the actual families of supports. A common implementation
from the record gives a batch for any polynomial-time test of a fixed
finite collection of these counts.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [Fintype ι] {tier : ι → Fin 4}

/-- The static data of one allowed observation. -/
inductive Statistic (tier : ι → Fin 4)
  | population (j : Fin 4) (I : Finset ι) (hj : 0 < j) (hi : I ⊆ group tier j)
  | containment (j k : Fin 4) (I J : Finset ι)
      (hj : 0 < j) (hjk : j < k) (hi : I ⊆ group tier j) (hJ : J ⊆ group tier k)
  | overlap (I : Finset ι) (hi : I ⊆ group tier 2)

/-- Direct incidence counts. Halving the off-diagonal count removes
the two orientations of each overlapping pair. -/
def Statistic.quantity (n : ℕ) (f : ι → Multiset ℕ) : Statistic tier → ℕ
  | .population j I _ _ => (family n j.val f I).card
  | .containment j k I J _ _ _ _ =>
      ((family n j.val f I ×ˢ family n k.val f J).filter fun z => z.1 ⊆ z.2).card
  | .overlap I _ => ((family n 2 f I).offDiag.filter fun z => (z.1 ∩ z.2).Nonempty).card / 2

variable [LinearOrder ι]

/-- Implementation on numerical data, using no access to the labels. -/
def Statistic.read (n : ℕ) (r : Record ι) : Statistic tier → ℕ
  | .population _ I _ _ => Record.population I r
  | .containment j _ I J _ _ _ _ => Record.containment n j.val I J r
  | .overlap I _ => Record.overlap n I r

theorem Statistic.read_eq {n : ℕ} (hn : 0 < n) {f : ι → Multiset ℕ}
    (place : placed n tier f) (a : Statistic tier) :
    a.read n (Record.ofTuple f) = a.quantity n f := by
  cases a with
  | population _ _ hj hi => exact Record.population_eq place hj hi
  | containment _ _ _ _ hj hjk hi hJ =>
    exact Record.containment_eq hn place place.large hj hjk hi hJ
  | overlap I hi =>
    rw [read, quantity, ← Record.twice_overlap_eq hn place hi, Nat.mul_div_cancel_left _ (by decide)]

variable {Y : Type} {src : Y ↪ List Bool} {n : Y → ℕ}

theorem Statistic.read_poly {r : Y → Record ι} (a : Statistic tier)
    (hn : ComputableInPolyTime n src encUnary) (hr : ComputableInPolyTime r src (encPi encUnary)) :
    ComputableInPolyTime (fun y => a.read (n y) (r y)) src encUnary := by
  cases a with
  | population _ I _ _ => exact Record.population_poly hr I
  | containment j _ I J _ _ _ _ => exact Record.containment_poly hn hr j.val I J
  | overlap I _ => exact Record.overlap_poly hn hr I

variable {α : Type}

/-- Labellings selected by their support families. The test sees exactly
the chosen populations, containments and intersections. -/
noncomputable def familyLabels (n : ℕ) (what : α → Statistic tier) (test : (α → ℕ) → Bool) :
    Finset (LayerPart n → ι) := by
  classical
  exact univ.filter fun l => placed n tier (packLabel l) ∧
    test (fun i => (what i).quantity n (packLabel l))

theorem familyLabels_eq {n : ℕ} (hn : 0 < n) (what : α → Statistic tier)
    (test : (α → ℕ) → Bool) :
    familyLabels n what test = labels n tier (fun r => test fun i => (what i).read n r) := by
  classical
  ext l
  simp only [familyLabels, mem_filter, mem_univ, true_and, mem_labels]
  apply and_congr_right
  intro h
  simp_rw [Statistic.read_eq hn h]

variable [Fintype α]

/-- The same incidence test can be applied to every cell of the
enumeration. The finite index type `α` is fixed over the whole input. -/
theorem familyLabels_from {table : ℕ → ℕ → ℕ} (oracle : Markers.CellOracle table)
    (what : α → Statistic tier) (hn : ComputableInPolyTime n src encUnary)
    (hp : ∀ y, 0 < n y) {test : Y → (α → ℕ) → Bool}
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd src (encPi encUnary)) encBool) :
    FromTable table src (fun y => (familyLabels (n y) what (test y)).card) := by
  simp_rw [familyLabels_eq (hp _)]
  apply labels_from oracle tier hn hp
  have input := fst src (encPi (Index := Coord ι) encUnary)
  have recd := snd src (encPi (Index := Coord ι) encUnary)
  have readAll : ComputableInPolyTime
      (fun p : Y × Record ι => fun i => (what i).read (n p.1) p.2)
      (encProd src (encPi encUnary)) (encPi encUnary) := by
    apply ComputableInPolyTime.pi
    exact fun i => (what i).read_poly (hn.comp input) recd
  exact ht.comp (input.prod readAll)

end GraphCounting.Wilf.PrimeSearch
