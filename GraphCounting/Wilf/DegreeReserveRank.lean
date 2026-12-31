module

public import GraphCounting.Wilf.DegreeReservePrefix
public import Mathlib.Order.PiLex

/-! # Lexicographic addresses of later assignments

Order the stars by side, block and column. Earlier assignments split
according to the first different star and its row. Each resulting
summand is the strip completion count of the indicated prefix.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion Insertion.Strip
open scoped Classical

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}

def key (v : Slot P I) : Bool ×ₗ ℕ ×ₗ ℕ :=
  toLex (v.1.val.1,toLex (v.1.val.2.val,v.2.val.val.val))

theorem key_inj : Function.Injective (key (P := P) (I := I)) := by
  rintro ⟨⟨⟨b,x⟩,hb⟩,v⟩ ⟨⟨⟨c,y⟩,hc⟩,w⟩ h
  simp only [key,toLex_inj,Prod.mk.injEq] at h
  obtain ⟨rfl,e,vert⟩ := h
  cases Fin.ext e
  have eq : v = w := Subtype.ext (Subtype.ext (Fin.ext vert))
  cases eq
  rfl

local instance slotOrder (P : Pattern side a) (I : Finset (Block side a)) :
    LinearOrder (Slot P I) := LinearOrder.lift' key key_inj

theorem word_inj : Function.Injective (word (S := S) (P := P) (I := I)) := by
  intro l h e
  exact funext fun B => Subtype.ext (funext fun v => congrFun e ⟨B,v⟩)

variable (l : Later S P I)

def prefixRank :=
  ∑ v : Slot P I, ∑ i : {i : Fin a // i < word l v},
    prefixCount S (fun w => w ≤ v) (fun w => if w = v then i.val else word l w)

abbrev Branch :=
  Σ v : Slot P I, Σ i : {i : Fin a // i < word l v},
    {g : Later S P I // ∀ w, w ≤ v → word g w = if w = v then i.val else word l w}

def drop : Branch l → {g : Later S P I // toLex (word g) < toLex (word l)}
  | ⟨v,i,g⟩ => ⟨g.val,v,fun w h => (g.property w h.le).trans (ite_eq_right h.ne),
    lt_of_eq_of_lt (by simpa using g.property v le_rfl) i.property⟩

theorem unique_drop : Function.Bijective (drop l) := by
  constructor
  · rintro ⟨v,i,⟨g,h⟩⟩ ⟨w,j,⟨f,h'⟩⟩ e
    have eq : g = f := congrArg Subtype.val e
    subst f
    have hv : word g v = i.val := by simpa using h v le_rfl
    have hw : word g w = j.val := by simpa using h' w le_rfl
    rcases lt_trichotomy v w with lt|rfl|gt
    · exact (i.property.ne (hv.symm.trans ((h' v lt.le).trans (ite_eq_right lt.ne)))).elim
    · cases Subtype.ext (hv.symm.trans hw) (a1 := i) (a2 := j)
      rfl
    · exact (j.property.ne (hw.symm.trans ((h w gt.le).trans (ite_eq_right gt.ne)))).elim
  · rintro ⟨g,v,eq,lt⟩
    refine ⟨⟨v,⟨word g v,lt⟩,⟨g,?_⟩⟩,rfl⟩
    intro w h
    rcases h.eq_or_lt with rfl|h
    · exact (ite_eq_left rfl).symm
    · exact (eq w h).trans (ite_eq_right h.ne).symm

theorem prefixRank_eq :
    prefixRank l = Nat.card {g : Later S P I // toLex (word g) < toLex (word l)} := by
  rw [← Nat.card_congr (Equiv.ofBijective (drop l) (unique_drop l))]
  simp only [prefixRank,Branch,Nat.card_sigma,prefixCount_eq]

private theorem ordinal {α β : Type} [Finite α] [LinearOrder β] (f : α → β)
    (inj : Function.Injective f) :
    ∃ e : α ≃ Fin (Nat.card α), ∀ y, Nat.card {x // f x < f y} = (e y).val := by
  let := Fintype.ofFinite α
  let := LinearOrder.lift' f inj
  let e := (Fintype.orderIsoFinOfCardEq α Nat.card_eq_fintype_card.symm).symm
  refine ⟨e.toEquiv,fun y => ?_⟩
  have t : {x // f x < f y} ≃ {j // j < e y} :=
    Equiv.subtypeEquiv e.toEquiv fun x => e.lt_iff_lt.symm
  rw [Nat.card_congr t,Nat.card_eq_fintype_card,Fintype.card_subtype,
    show univ.filter (· < e y) = Iio (e y) by ext; simp,Fin.card_Iio]
  rfl

theorem address_spec (S : Finset ℕ) (P : Pattern side a)
    (I : Finset (Block side a)) :
    ∃ e : Rank S P I, ∀ l, prefixRank l = (e l).val := by
  obtain ⟨e,eq⟩ := ordinal (fun l : Later S P I => toLex (word l))
    (toLex.injective.comp word_inj)
  exact ⟨e,fun l => (prefixRank_eq l).trans (eq l)⟩

def rank (S : Finset ℕ) (P : Pattern side a) (I : Finset (Block side a)) :
    Rank S P I :=
  let e := (address_spec S P I).choose
  have eq : ∀ l, prefixRank l = (e l).val := (address_spec S P I).choose_spec
  let f : Later S P I → Fin (Nat.card (Later S P I)) :=
    fun l => ⟨prefixRank l,(eq l).trans_lt (e l).isLt⟩
  have same : f = e := funext fun l => Fin.ext (eq l)
  Equiv.ofBijective f (same.symm ▸ e.bijective)

theorem rank_eq : (rank S P I l).val = prefixRank l :=
  rfl

end GraphCounting.Wilf.Degrees.Reserve
