module

public import GraphCounting.Wilf.PrimeForcing
public import GraphCounting.Wilf.LayerStats
public import GraphCounting.Wilf.MarkerTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! # Removing the common centralizer denominator

The four forced layers together have no repeated part. Consequently
every assignment to classes has the same product of centralizers, even
when the individual class sums change. Within each cell we clear this
product and divide by the factorials of that cell's populations.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers

/-- All forced parts, independent of the labelling. -/
def allParts (n : ℕ) : Multiset ℕ :=
  (lower n : Multiset ℕ) + (active n : Multiset ℕ) +
    (layer 2 n : Multiset ℕ) + (layer 3 n : Multiset ℕ)

/-- The correction factor can be computed directly from the four lists. -/
def layerProduct (n : ℕ) : ℕ :=
  (lower n).prod * (active n).prod * (layer 2 n).prod * (layer 3 n).prod

theorem allParts_prod (n : ℕ) : (allParts n).prod = layerProduct n := by
  simp [allParts, layerProduct, Nat.mul_assoc]

theorem layer_factor_count {n j x : ℕ} (hx : x ∈ (layer j n : Multiset ℕ)) :
    x.primeFactors.card = j := by
  rw [layer_multiset] at hx
  obtain ⟨A, ha, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨sub, hcard⟩ := mem_powersetCard.mp (mem_val.mp ha)
  rw [support_eq sub, hcard]

private theorem prime_factor_count {n x : ℕ}
    (hx : x ∈ (lower n : Multiset ℕ) + (active n : Multiset ℕ)) : x.primeFactors.card = 1 := by
  have hp : x.Prime := (Multiset.mem_add.mp hx).elim
    (fun h => ((mem_lower n x).mp h).1) (fun h => ((mem_active n x).mp h).1)
  rw [hp.primeFactors, card_singleton]

/-- Distinct layers have distinct numbers of prime factors, except
for the first two prime lists, which lie in disjoint intervals. -/
theorem allParts_nodup (n : ℕ) : (allParts n).Nodup := by
  rw [allParts, Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨combined_nodup n, layer_nodup 2 n, ?_⟩, layer_nodup 3 n, ?_⟩
  · apply Multiset.disjoint_left.mpr
    intro x hx hy
    have := prime_factor_count hx
    have := layer_factor_count hy
    omega
  · apply Multiset.disjoint_left.mpr
    intro x hx hy
    have := layer_factor_count hy
    rcases Multiset.mem_add.mp hx with h | h
    · have := prime_factor_count h
      omega
    · have := layer_factor_count h
      omega

theorem z_eq_prod {s : Multiset ℕ} (hs : s.Nodup) : z s = s.prod := by
  have ones : ∏ j ∈ s.toFinset, (s.count j).factorial = 1 := by
    refine prod_eq_one fun j hj => ?_
    rw [Multiset.count_eq_one_of_mem hs (Multiset.mem_toFinset.mp hj), Nat.factorial_one]
  rw [z, ones, Nat.mul_one]

variable {ι : Type} [Fintype ι]

theorem centralizer_product {n : ℕ} {f : ι → Multiset ℕ} (hf : ∑ i, f i = allParts n) :
    ∏ i, z (f i) = layerProduct n := by
  rw [← allParts_prod, ← hf, Multiset.prod_sum]
  refine prod_congr rfl fun i _ => z_eq_prod ?_
  have hle : f i ≤ ∑ j, f j := single_le_sum (f := f)
    (fun _ _ => Multiset.zero_le _) (mem_univ _)
  rw [hf] at hle
  exact Multiset.nodup_of_le hle (allParts_nodup n)

/-- Convert the integer mass in one cell into its unweighted count. -/
def correctCell (n : ℕ) (S : ι → ℕ) (y : ℕ) : ℕ :=
  y * layerProduct n / ∏ i, (S i).factorial

theorem correctCell_sum {n : ℕ} {S K : ι → ℕ} {T : Finset (ι → Multiset ℕ)}
    (shape : ∀ f ∈ T, f ∈ tuples S K) (forced : ∀ f ∈ T, ∑ i, f i = allParts n) :
    correctCell n S (∑ f ∈ T, ∏ i, classSize (S i) (f i)) = T.card := by
  have scale : (∑ f ∈ T, ∏ i, classSize (S i) (f i)) * layerProduct n =
      T.card * ∏ i, (S i).factorial := by
    rw [sum_mul, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun f hf => ?_
    rw [← centralizer_product (forced f hf), tuple_mass (shape f hf)]
  rw [correctCell, scale, Nat.mul_div_cancel _ (prod_pos fun _ _ => Nat.factorial_pos _)]

/-- A direct cardinality formula in terms of the integer cell query.
Only cells satisfying the forcing constraints need to be read. -/
theorem correctCell_eq [LinearOrder ι] {n : ℕ} {S K : ι → ℕ} {A : ι × ι → ℕ}
    (forced : ∀ f ∈ tuples S K, (∀ i ∈ triangle ι, entry f i = A i) →
      ∑ i, f i = allParts n) :
    correctCell n S (cell S K A) = #{f ∈ tuples S K | ∀ i ∈ triangle ι, entry f i = A i} := by
  apply correctCell_sum (K := K)
  · exact fun _ h => (mem_filter.mp h).1
  · exact fun f h => forced f (mem_filter.mp h).1 (mem_filter.mp h).2

section Time

open Turing.MultiTapeTM ComputableInPolyTime

variable {Y : Type} {src : Y ↪ List Bool} {n y : Y → ℕ} {S : Y → ι → ℕ}

private theorem product_poly {xs : Y → List ℕ}
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun a => (xs a).prod) src encNat := by
  have h := binary_prod.comp ((ComputableInPolyTime.map unary_to_binary).comp hx)
  change ComputableInPolyTime (fun a => ((xs a).map id).prod) src encNat at h
  simpa only [List.map_id] using h

@[fun_prop] theorem layerProduct_poly (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun a => layerProduct (n a)) src encNat :=
  binary_mul' (binary_mul' (binary_mul' (product_poly (lower_poly hn))
    (product_poly (active_poly hn))) (product_poly (layer_poly 2 hn)))
    (product_poly (layer_poly 3 hn))

/-- The entire mass correction uses binary products and one division.
The populations and the layer parameter are supplied in unary. -/
theorem correctCell_poly (hn : ComputableInPolyTime n src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun a => S a i) src encUnary)
    (hy : ComputableInPolyTime y src encNat) :
    ComputableInPolyTime (fun a => correctCell (n a) (S a) (y a)) src encNat := by
  have facts := binary_prod_poly univ (a := fun a i => (S a i).factorial)
    fun i => binary_factorial.comp (hs i)
  exact binary_div' (binary_mul' hy (layerProduct_poly hn)) facts

end Time
end GraphCounting.Wilf.PrimeSearch
