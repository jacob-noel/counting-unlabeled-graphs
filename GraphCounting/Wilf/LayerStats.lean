module

public import GraphCounting.Wilf.PrimeLayers
public import GraphCounting.Wilf.MarkerWeights
public import GraphCounting.Wilf.PaddingQueries
public import Mathlib.Data.Nat.Squarefree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Prime sets, gcds and layer statistics

Prime factorization inverts the product map on every support. The gcd
of two products is the product of the common primes. The prescribed
statistics of an entire layer are computed by direct list operations
before any oracle replies are received.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Turing.MultiTapeTM ComputableInPolyTime

theorem active_prime {n p : ℕ} (hp : p ∈ (active n).toFinset) : p.Prime := by
  rw [active_finset] at hp
  exact (Finset.mem_filter.mp hp).2

/-- Factorization is an explicit left inverse. -/
theorem support_eq {n : ℕ} {s : Finset ℕ} (hs : s ⊆ (active n).toFinset) :
    (∏ p ∈ s, p).primeFactors = s :=
  Nat.primeFactors_prod fun _ hp => active_prime (hs hp)

theorem product_squarefree {n : ℕ} {s : Finset ℕ} (hs : s ⊆ (active n).toFinset) :
    Squarefree (∏ p ∈ s, p) := by
  have sq := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [support_eq hs] at sq

theorem gcd_product {n : ℕ} {s t : Finset ℕ} (hs : s ⊆ (active n).toFinset)
    (ht : t ⊆ (active n).toFinset) :
    (∏ p ∈ s, p).gcd (∏ p ∈ t, p) = ∏ p ∈ s ∩ t, p := by
  have sq := product_squarefree hs
  have common := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ (∏ p ∈ t, p)) sq
  rw [← Nat.prod_primeFactors_of_squarefree common,
    Nat.primeFactors_gcd sq.ne_zero (product_squarefree ht).ne_zero, support_eq hs, support_eq ht]

theorem product_injective (j n : ℕ) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) ((active n).toFinset.powersetCard j) := by
  intro s hs t ht eq
  exact (support_eq (Finset.mem_powersetCard.mp hs).1).symm.trans
    ((congrArg Nat.primeFactors eq).trans (support_eq (Finset.mem_powersetCard.mp ht).1))

theorem layer_multiset (j n : ℕ) :
    (layer j n : Multiset ℕ) =
      ((active n).toFinset.powersetCard j).val.map (fun s => ∏ p ∈ s, p) := by
  rw [← Finset.image_val_of_injOn (product_injective j n), ← layer_finset,
    List.toFinset_val, (layer_nodup j n).dedup]

theorem layer_length (j : ℕ) {n : ℕ} (hn : 0 < n) : (layer j n).length = n.choose j := by
  rw [← List.toFinset_card_of_nodup (layer_nodup j n), layer_finset,
    Finset.card_image_of_injOn (product_injective j n), Finset.card_powersetCard,
    List.toFinset_card_of_nodup (active_nodup n), active_length hn]

/-- A direct list implementation of the sum over two classes. -/
def between (xs ys : List ℕ) : ℕ :=
  (xs.map fun x => (ys.map (Nat.gcd x)).sum).sum

/-- Subtract the diagonal and count each unordered pair just once. -/
def within (xs : List ℕ) : ℕ := (between xs xs - xs.sum) / 2

theorem between_eq (xs ys : List ℕ) : between xs ys = Markers.cross xs ys := by
  simp [between, Markers.cross, gcdSum]

theorem within_eq (xs : List ℕ) : within xs = G xs := by
  simp [within, between_eq, G, orderedSum, Markers.cross]

section Time

variable {X : Type} {src : X ↪ List Bool} {xs ys : X → List ℕ}

@[fun_prop] theorem between_poly (hx : ComputableInPolyTime xs src (encList encUnary))
    (hy : ComputableInPolyTime ys src (encList encUnary)) :
    ComputableInPolyTime (fun x => between (xs x) (ys x)) src encUnary := by
  unfold between
  apply unary_sum.comp
  apply mapWithInput hx
  apply unary_sum.comp
  apply mapWithInput (hy.comp (fst src encUnary))
  exact Padding.gcd_poly ((snd src encUnary).comp (fst _ encUnary)) (snd _ encUnary)

@[fun_prop] theorem within_poly (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => within (xs x)) src encUnary :=
  unary_div' (unary_sub' (between_poly hx hx) (unary_sum.comp hx)) (const 2)

@[fun_prop] theorem cross_poly (hx : ComputableInPolyTime xs src (encList encUnary))
    (hy : ComputableInPolyTime ys src (encList encUnary)) :
    ComputableInPolyTime (fun x => Markers.cross (xs x) (ys x)) src encUnary := by
  simp_rw [← between_eq]
  exact between_poly hx hy

@[fun_prop] theorem G_poly (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => G (xs x)) src encUnary := by
  simp_rw [← within_eq]
  exact within_poly hx

end Time
end GraphCounting.Wilf.PrimeSearch
