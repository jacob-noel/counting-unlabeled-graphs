module

public import GraphCounting.Wilf.LayerChecks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Computing the layer test from the unary coordinates of a cell -/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [LinearOrder ι] [Fintype ι] {Y : Type} {src : Y ↪ List Bool}
  {n : Y → ℕ} {A : Y → ι × ι → ℕ} {S K : Y → ι → ℕ}
  (hn : ComputableInPolyTime n src encUnary)
  (hs : ∀ i, ComputableInPolyTime (fun y => S y i) src encUnary)
  (hk : ∀ i, ComputableInPolyTime (fun y => K y i) src encUnary)
  (ha : ∀ a ∈ triangle ι, ComputableInPolyTime (fun y => A y a) src encUnary)

include hn hs hk ha

theorem primeCheck_poly (F V : Finset ι) :
    ComputableInPolyTime (fun y => primeCheck (n y) F V (S y) (K y) (A y)) src encBool := by
  have low := lower_poly hn
  have l := low.length_list'
  have card := bool_and' (unary_beq (sum_poly F hk) l) (unary_beq (sum_poly V hk) hn)
  have s₁ := unary_beq (sum_poly F hs) (unary_sum.comp low)
  have s₂ := unary_beq (sum_poly V hs) (unary_sum.comp (active_poly hn))
  have high := active_poly hn
  have g₁ := unary_beq (unionG_poly ha F) (G_poly low)
  have g₂ := unary_beq (unionG_poly ha V) (G_poly high)
  have both := unary_beq (unionCross_poly ha hs F V) (cross_poly low high)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' card s₁) s₂) g₁) g₂) both

theorem productCheck_poly (j : ℕ) (I V : Finset ι) :
    ComputableInPolyTime (fun y => productCheck (n y) j I V (S y) (K y) (A y)) src encBool := by
  have items := layer_poly j hn
  have card := unary_beq (sum_poly I hk) items.length_list'
  have total := unary_beq (sum_poly I hs) (unary_sum.comp items)
  have outer := unary_beq (unionCross_poly ha hs I V) (cross_poly items (active_poly hn))
  have inner := unary_beq (unionG_poly ha I) (G_poly items)
  exact bool_and' (bool_and' (bool_and' card total) outer) inner

omit hk in
theorem crossCheck_poly (F E T : Finset ι) :
    ComputableInPolyTime (fun y => crossCheck (n y) F E T (S y) (A y)) src encBool := by
  have low := lower_poly hn
  have edges := layer_poly 2 hn
  have triples := layer_poly 3 hn
  have fe := unary_beq (unionCross_poly ha hs F E) (cross_poly low edges)
  have ft := unary_beq (unionCross_poly ha hs F T) (cross_poly low triples)
  have et := unary_beq (unionCross_poly ha hs E T) (cross_poly edges triples)
  exact bool_and' (bool_and' fe ft) et

theorem layerCheck_poly (F V E T : Finset ι) :
    ComputableInPolyTime (fun y => layerCheck (n y) F V E T (S y) (K y) (A y)) src encBool :=
  bool_and' (bool_and' (bool_and' (primeCheck_poly hn hs hk ha F V)
    (productCheck_poly hn hs hk ha 2 E V)) (productCheck_poly hn hs hk ha 3 T V))
    (crossCheck_poly hn hs ha F E T)

end GraphCounting.Wilf.PrimeSearch
