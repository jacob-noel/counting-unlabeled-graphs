module

public import GraphCounting.Wilf.Support

/-! # Typed selections of colours

A selected group is specified within one layer. These constructors
attach its tier automatically and expose each statistic directly
on the corresponding subsets of the abstract vertex set.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open PrimeSearch Finset

variable {V : Type} [Fintype V] {A : Fin 4 → Type}

def colourSet (j : Fin 4) (I : Finset (A j)) : Finset (Colour A) :=
  I.map ⟨Sigma.mk j, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

noncomputable def cells (a : Assignment V A) (j : Fin 4) (I : Finset (A j)) :
    Finset (Cell V j) := selected a j (colourSet j I)

@[simp] theorem mem_cells {a : Assignment V A} {j : Fin 4} {I : Finset (A j)} {s : Cell V j} :
    s ∈ cells a j I ↔ a j s ∈ I := by
  rw [cells, mem_selected, colourSet, mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    have eq : b = a j s := eq_of_heq (Sigma.mk.inj he).2
    exact eq ▸ hb
  · exact fun h => ⟨_, h, rfl⟩

variable [∀ j, Fintype (A j)]

theorem colourSet_subset (j : Fin 4) (I : Finset (A j)) :
    colourSet j I ⊆ group (tier A) j := by
  intro c hc
  obtain ⟨b, _, rfl⟩ := mem_map.mp hc
  exact mem_filter.mpr ⟨mem_univ _,rfl⟩

def population (j : Fin 4) (hj : 0 < j) (I : Finset (A j)) : Statistic (tier A) :=
  .population j (colourSet j I) hj (colourSet_subset j I)

def containment (j k : Fin 4) (hj : 0 < j) (hjk : j < k)
    (I : Finset (A j)) (J : Finset (A k)) : Statistic (tier A) :=
  .containment j k (colourSet j I) (colourSet k J) hj hjk
    (colourSet_subset j I) (colourSet_subset k J)

def overlap (I : Finset (A 2)) : Statistic (tier A) :=
  .overlap (colourSet 2 I) (colourSet_subset 2 I)

variable [DecidableEq V] (a : Assignment V A)

theorem quantity_population (j : Fin 4) (hj : 0 < j) (I : Finset (A j)) :
    quantity a (population j hj I) = (cells a j I).card := rfl

theorem quantity_containment (j k : Fin 4) (hj : 0 < j) (hjk : j < k)
    (I : Finset (A j)) (J : Finset (A k)) :
    quantity a (containment j k hj hjk I J) =
      ((cells a j I ×ˢ cells a k J).filter fun z => z.1.val ⊆ z.2.val).card := rfl

theorem quantity_overlap (I : Finset (A 2)) :
    quantity a (overlap I) =
      ((cells a 2 I).offDiag.filter fun z => (z.1.val ∩ z.2.val).Nonempty).card / 2 := rfl

theorem containment_zero_iff (j k : Fin 4) (hj : 0 < j) (hjk : j < k)
    (I : Finset (A j)) (J : Finset (A k)) :
    quantity a (containment j k hj hjk I J) = 0 ↔
      ∀ (s : Cell V j) (t : Cell V k), a j s ∈ I → a k t ∈ J → ¬ s.val ⊆ t.val := by
  rw [quantity_containment, card_filter_eq_zero_iff]
  constructor
  · exact fun h s t hs ht => h (s,t)
      (mem_product.mpr ⟨mem_cells.mpr hs, mem_cells.mpr ht⟩)
  · intro h z hz
    obtain ⟨hs,ht⟩ := mem_product.mp hz
    exact h _ _ (mem_cells.mp hs) (mem_cells.mp ht)

/-- A single overlapping pair contributes two distinct ordered
comparisons, so halving cannot hide a nonzero count. -/
theorem overlap_zero_iff (I : Finset (A 2)) :
    quantity a (overlap I) = 0 ↔
      ∀ s t : Cell V 2, a 2 s ∈ I → a 2 t ∈ I → (s.val ∩ t.val).Nonempty → s = t := by
  rw [quantity_overlap]
  let T := (cells a 2 I).offDiag.filter fun z => (z.1.val ∩ z.2.val).Nonempty
  constructor
  · intro h s t hs ht inter
    change T.card / 2 = 0 at h
    by_contra ne
    have st : (s,t) ∈ T := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_cells.mpr hs, mem_cells.mpr ht, ne⟩, inter⟩
    have ts : (t,s) ∈ T := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨mem_cells.mpr ht, mem_cells.mpr hs, Ne.symm ne⟩,
        (show (t.val ∩ s.val).Nonempty by rw [inter_comm]; exact inter)⟩
    have : 1 < T.card := one_lt_card.mpr ⟨(s,t), st, (t,s), ts, fun e => ne (congrArg Prod.fst e)⟩
    omega
  · intro h
    have empty : T.card = 0 := by
      apply card_filter_eq_zero_iff.mpr
      intro z hz hi
      obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp hz
      exact ne (h _ _ (mem_cells.mp hs) (mem_cells.mp ht) hi)
    change T.card / 2 = 0
    rw [empty, Nat.zero_div]

end GraphCounting.Wilf.Support
