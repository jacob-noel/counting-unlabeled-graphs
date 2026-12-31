module

public import GraphCounting.Wilf.SupportEquiv

/-! # Reading the same observations on abstract subsets

An agreeing assignment selects exactly the supports obtained by
sending its vertices to their prime coordinates. This map preserves
and reflects inclusion, equality and nonempty intersection. In
particular the two orientations in the overlap count are preserved.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open Finset PrimeSearch

variable {V : Type} [Fintype V] {A : Fin 4 → Type} [∀ j, Fintype (A j)]
variable {n : ℕ} {a : Assignment V A} {l : Placed n A} {e : Coordinates V n}

def primeMap (e : Coordinates V n) (j : Fin 4) : Cell V j ↪ Finset ℕ :=
  ⟨primeSet e, primeSet_injective e⟩

theorem Agrees.mem_family (h : Agrees e a l) {j : Fin 4} (hj : 0 < j)
    (I : Finset (Colour A)) (s : Cell V j) :
    primeSet e s ∈ family n j.val (packLabel l.val) I ↔ s ∈ selected a j I := by
  rw [mem_label_family l.val (show 1 ≤ j.val from hj) (show j.val ≤ 3 by omega) (primeSet_mem e s),
    mem_selected]
  exact iff_of_eq (congrArg (· ∈ I) (h j hj s))

theorem Agrees.family_eq (h : Agrees e a l) {j : Fin 4} (hj : 0 < j) (I : Finset (Colour A)) :
    family n j.val (packLabel l.val) I = (selected a j I).map (primeMap e j) := by
  ext s
  constructor
  · intro hs
    obtain ⟨x, rfl⟩ := exists_primeSet e (j := j) (family_subset _ _ _ _ hs)
    exact mem_map.mpr ⟨x, (h.mem_family hj I x).mp hs, rfl⟩
  · intro hs
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hs
    exact (h.mem_family hj I x).mpr hx

variable [DecidableEq V]

private theorem offDiag_filter {α : Type} [DecidableEq α] (S : Finset α)
    (p : α × α → Prop) [DecidablePred p] :
    S.offDiag.filter p = (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ p z := by
  ext z
  simp only [mem_filter, mem_product, mem_offDiag, and_assoc]

/-- Transport all three kinds of observation, with the same threshold
test and the same selected labels on both sides. -/
theorem Agrees.quantity_eq (h : Agrees e a l) (s : Statistic (tier A)) :
    s.quantity n (packLabel l.val) = quantity a s := by
  cases s with
  | population j I hj _ =>
    rw [Statistic.quantity, quantity, h.family_eq hj I, card_map]
  | containment j k I J hj hjk _ _ =>
    rw [Statistic.quantity, quantity, h.family_eq hj I, h.family_eq (hj.trans hjk) J,
      ← prodMap_map_product, filter_map, card_map]
    exact congrArg Finset.card (filter_congr fun _ _ => primeSet_subset e)
  | overlap I _ =>
    have h2 : family n 2 (packLabel l.val) I = (selected a 2 I).map (primeMap e 2) :=
      h.family_eq (show (0 : Fin 4) < 2 by decide) I
    rw [Statistic.quantity, quantity, h2, offDiag_filter, offDiag_filter,
      ← prodMap_map_product, filter_map, card_map]
    apply congrArg (fun x : ℕ => x / 2)
    exact congrArg Finset.card (filter_congr fun _ _ =>
      and_congr (not_congr (primeSet_injective e).eq_iff) (primeSet_inter e))

theorem quantity_eq [Unique (A 0)] (hn : 0 < n) (size : Fintype.card V = n)
    (a : Assignment V A) (s : Statistic (tier A)) :
    s.quantity n (packLabel (placedEquiv A hn size a).val) = quantity a s :=
  (agrees_withCoordinates (coordinates hn size) a).quantity_eq s

end GraphCounting.Wilf.Support
