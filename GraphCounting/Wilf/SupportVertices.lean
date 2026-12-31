module

public import GraphCounting.Wilf.SupportData

/-! # Prime coordinates on subsets

A bijection between vertices and active primes acts on every layer.
The product map is injective even across different positive layers,
because the prime factors recover the entire support.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open Finset PrimeSearch

abbrev Coordinates (V : Type) (n : ℕ) := V ≃ ↥(active n).toFinset

variable {V : Type} {n : ℕ} {j k : Fin 4}

noncomputable def coordinates [Fintype V] (hn : 0 < n) (size : Fintype.card V = n) :
    Coordinates V n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (active_nodup n), active_length hn, size])

variable (e : Coordinates V n)

def vertex : V ↪ ℕ := e.toEmbedding.trans (Function.Embedding.subtype _)

def primeSet (s : Cell V j) : Finset ℕ := s.val.map (vertex e)

theorem primeSet_mem (s : Cell V j) :
    primeSet e s ∈ (active n).toFinset.powersetCard j.val := by
  apply mem_powersetCard.mpr
  constructor
  · intro p hp
    obtain ⟨v, _, rfl⟩ := mem_map.mp hp
    exact (e v).property
  · rw [primeSet, card_map, s.property]

theorem primeSet_injective : Function.Injective (primeSet (j := j) e) :=
  fun _ _ h => Subtype.ext (map_injective (vertex e) h)

theorem primeSet_subset {s : Cell V j} {t : Cell V k} :
    primeSet e s ⊆ primeSet e t ↔ s.val ⊆ t.val := map_subset_map

theorem primeSet_inter [DecidableEq V] {s : Cell V j} {t : Cell V k} :
    (primeSet e s ∩ primeSet e t).Nonempty ↔ (s.val ∩ t.val).Nonempty := by
  rw [primeSet, primeSet, ← map_inter, map_nonempty]

theorem exists_primeSet {u : Finset ℕ}
    (hu : u ∈ (active n).toFinset.powersetCard j.val) : ∃ s : Cell V j, primeSet e s = u := by
  obtain ⟨sub, hc⟩ := mem_powersetCard.mp hu
  let w := u.subtype (· ∈ (active n).toFinset)
  let s := w.map e.symm.toEmbedding
  have eq : s.map (vertex e) = u := by
    have id : e.symm.toEmbedding.trans (vertex e) =
        Function.Embedding.subtype (· ∈ (active n).toFinset) := by
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    rw [show s = w.map e.symm.toEmbedding from rfl, map_map, id]
    exact subtype_map_of_mem fun _ h => sub h
  have count := congrArg Finset.card eq
  rw [card_map, hc] at count
  exact ⟨⟨s,count⟩,eq⟩

def part (hj : 0 < j) (s : Cell V j) : LayerPart n :=
  supportPart (show 1 ≤ j.val from hj) (show j.val ≤ 3 by omega) (primeSet_mem e s)

theorem factors_part (hj : 0 < j) (s : Cell V j) :
    (part e hj s).val.primeFactors = primeSet e s :=
  support_eq (mem_powersetCard.mp (primeSet_mem e s)).1

theorem part_layer (hj : 0 < j) (s : Cell V j) : (part e hj s).val ∈ (layer j.val n : Multiset ℕ) :=
  product_mem_layer (primeSet_mem e s)

theorem exists_part (hj : 0 < j) {x : LayerPart n} (hx : x.val ∈ (layer j.val n : Multiset ℕ)) :
    ∃ s : Cell V j, part e hj s = x := by
  rw [layer_multiset] at hx
  obtain ⟨t, ht, eq⟩ := Multiset.mem_map.mp hx
  obtain ⟨s, rfl⟩ := exists_primeSet e (j := j) (mem_val.mp ht)
  exact ⟨s, Subtype.ext eq⟩

theorem not_lower (hj : 0 < j) (s : Cell V j) :
    (part e hj s).val ∉ (lower n : Multiset ℕ) := by
  intro hx
  obtain ⟨prime, low⟩ := (mem_lower n _).mp hx
  have inSet : (part e hj s).val ∈ primeSet e s := by
    rw [← factors_part e hj s, prime.primeFactors]
    exact mem_singleton_self _
  have ha := (mem_powersetCard.mp (primeSet_mem e s)).1 inSet
  exact low.not_ge ((mem_active n _).mp (List.mem_toFinset.mp ha)).2.1

theorem colour_eq {A : Fin 4 → Type} (a : Assignment V A) {s : Cell V j} {t : Cell V k}
    {hj : 0 < j} {hk : 0 < k} (he : part e hj s = part e hk t) :
    (⟨j,a j s⟩ : Colour A) = ⟨k,a k t⟩ := by
  have eq : primeSet e s = primeSet e t := by
    rw [← factors_part e hj s, ← factors_part e hk t, he]
  have jk : j = k := by
    have h := congrArg Finset.card eq
    rw [primeSet, primeSet, card_map, card_map, s.property, t.property] at h
    exact Fin.ext h
  subst k
  rw [primeSet_injective e eq]

end GraphCounting.Wilf.Support
