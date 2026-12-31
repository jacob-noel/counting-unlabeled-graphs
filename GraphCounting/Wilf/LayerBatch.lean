module

public import GraphCounting.Wilf.LayerCells
public import GraphCounting.Wilf.SingletonBatch

/-! # A batch for all selected cells

The caller supplies a Boolean test of the numerical data for one cell.
We recover the integer mass, correct it to an unweighted count on passing
cells, then sum over a polynomial box. All coordinates are unary.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers Turing.MultiTapeTM ComputableInPolyTime

variable {ι Y : Type} [Fintype ι] [LinearOrder ι] {src : Y ↪ List Bool}
  {n : Y → ℕ}

namespace Record

variable {r : Y → Record ι}

theorem sizes_poly (hr : ComputableInPolyTime r src (encPi encUnary)) (i : ι) :
    ComputableInPolyTime (fun y => sizes (r y) i) src encUnary :=
  (pi_apply encUnary (Sum.inl i)).comp hr

theorem counts_poly (hr : ComputableInPolyTime r src (encPi encUnary)) (i : ι) :
    ComputableInPolyTime (fun y => counts (r y) i) src encUnary :=
  (pi_apply encUnary (Sum.inr (Sum.inl i))).comp hr

theorem matrix_poly (hr : ComputableInPolyTime r src (encPi encUnary)) (a : ι × ι) :
    ComputableInPolyTime (fun y => matrix (r y) a) src encUnary := by
  unfold matrix
  by_cases ha : a ∈ triangle ι
  · simp only [dite_eq_left ha]
    exact (pi_apply encUnary (Sum.inr (Sum.inr ⟨a,ha⟩))).comp hr
  · simp only [dite_eq_right ha]
    exact const 0

theorem check_poly (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src (encPi encUnary)) (tier : ι → Fin 4) :
    ComputableInPolyTime (fun y => check (n y) tier (r y)) src encBool :=
  layerCheck_poly (S := fun y => sizes (r y)) (K := fun y => counts (r y))
    (A := fun y => matrix (r y)) hn (sizes_poly hr) (counts_poly hr)
      (fun a _ => matrix_poly hr a) _ _ _ _

theorem count_from {table : ℕ → ℕ → ℕ} (oracle : Markers.CellOracle table)
    (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src (encPi encUnary)) (tier : ι → Fin 4) :
    FromTable table src (fun y => count (n y) tier (r y)) := by
  have mass : FromTable table src (fun y => cell (sizes (r y)) (counts (r y)) (matrix (r y))) :=
    oracle (sizes := fun y => sizes (r y)) (counts := fun y => counts (r y))
      (matrix := fun y => matrix (r y)) (sizes_poly hr) (counts_poly hr) (matrix_poly hr)
  apply mass.post (d := fun p => if check (n p.1) tier (r p.1) then
      correctCell (n p.1) (sizes (r p.1)) p.2 else 0)
  have input := fst src encNat
  have correct := correctCell_poly (S := fun p : Y × ℕ => sizes (r p.1))
    (hn.comp input) (fun i => (sizes_poly hr i).comp input) (snd src encNat)
  exact ((check_poly hn hr tier).comp input).ite correct (const 0)

end Record

/-- Upper bound for each coordinate, allowing the endpoints. -/
def limit (n : ℕ) : ℕ := (allParts n).sum ^ 2 + 1

theorem limit_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun y => limit (n y)) src encUnary := by
  simp only [limit, allParts, Multiset.sum_add, Multiset.sum_coe]
  have primes := unary_add' (unary_sum.comp (lower_poly hn)) (unary_sum.comp (active_poly hn))
  have pairs := unary_sum.comp (layer_poly 2 hn)
  have triples := unary_sum.comp (layer_poly 3 hn)
  exact unary_add' ((unary_pow 2).comp (unary_add' (unary_add' primes pairs) triples)) (const 1)

noncomputable def records (ι : Type) [Fintype ι] [LinearOrder ι] (n : ℕ) : Finset (Record ι) :=
  Fintype.piFinset fun _ => range (limit n)

noncomputable def total (n : ℕ) (tier : ι → Fin 4) (test : Record ι → Bool) : ℕ :=
  ∑ r ∈ records ι n, if test r then Record.count n tier r else 0

theorem total_from {table : ℕ → ℕ → ℕ} (oracle : Markers.CellOracle table)
    (tier : ι → Fin 4) (hn : ComputableInPolyTime n src encUnary)
    {test : Y → Record ι → Bool}
    (ht : ComputableInPolyTime (Function.uncurry test) (encProd src (encPi encUnary)) encBool) :
    FromTable table src (fun y => total (n y) tier (test y)) := by
  have input := fst src (encPi (Index := Coord ι) encUnary)
  have recd := snd src (encPi (Index := Coord ι) encUnary)
  have cells := Record.count_from oracle (hn.comp input) recd tier
  have choose := (ht.comp (fst _ encNat)).ite (snd _ encNat) (const 0)
  exact FromTable.sum_all (limit_poly hn) (cells.post choose)

end GraphCounting.Wilf.PrimeSearch
