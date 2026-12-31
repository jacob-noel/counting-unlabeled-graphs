module

public import GraphCounting.Wilf.DiagonalLabels

/-! # Reading the arrows and the perfect matching on zero cells -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal.Drawing

open Finset
open scoped Classical

variable {V α : Type} [DecidableEq V] {d : Drawing V α} {m : ℕ}

theorem Base.mono [Fintype V] (h : d.Base m) (c : Tag) (s : Pairs V) :
    d.label s = .filler c ↔ ∀ v ∈ s.val, d.color v = c := by
  let S := univ.filter fun x => d.color x = c
  let U := univ.filter fun p : Pairs V => ∀ v ∈ p.val, d.color v = c
  have eq : U.card = S.card.choose 2 := by
    rw [← card_powersetCard]
    apply card_bij (fun u _ => u.val)
    · intro u hu
      exact mem_powersetCard.mpr ⟨fun v hv => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hu).2 v hv⟩, u.property⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro t ht
      obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
      exact ⟨⟨t,size⟩,mem_filter.mpr ⟨mem_univ _,fun _ hv => (mem_filter.mp (sub hv)).2⟩, rfl⟩
  have full : (univ.filter fun t => d.label t = .filler c) = U := by
    apply eq_of_subset_of_card_le
    · intro t ht
      refine mem_filter.mpr ⟨mem_univ _,fun v hv => ?_⟩
      have ok := h.ends v t hv
      rw [(mem_filter.mp ht).2] at ok
      exact ok
    · rw [eq, show S.card = quota m c.2 by simpa [S, num] using h.points c]
      exact (h.fillers c).ge
  simpa [U] using show s ∈ (univ.filter fun t => d.label t = .filler c) ↔ s ∈ U by rw [full]

variable [Fintype V]

theorem Base.filler (h : d.Base m) (x y : V) (c : Tag) :
    d.edge x y = .filler c ↔ d.color x = c ∧ d.color y = c := by
  by_cases ne : x = y
  · simp [ne,edge]
  rw [← edge_pair _ _ _ ne, h.mono]
  simp [pair]

theorem Base.ends_edge (h : d.Base m) (x y : V) :
    permits (d.color x) (d.edge x y) ∧ permits (d.color y) (d.edge x y) := by
  by_cases ne : x = y
  · simp [edge,ne,permits]
  rw [← edge_pair _ _ _ ne]
  exact ⟨h.ends x _ (by simp [pair]),h.ends y _ (by simp [pair])⟩

theorem Base.same (h : d.Base m) {x y : V} (he : d.axis x = d.axis y) :
    d.color x = d.color y ∧ d.edge x y = .filler (d.color x) ∨
    d.bit x ≠ d.bit y ∧ (d.edge x y = .plain (d.axis x) ∨ d.Arrow x y ∨ d.Arrow y x) := by
  by_cases eq : d.color x = d.color y
  · exact .inl ⟨eq, (h.filler _ _ _).mpr ⟨rfl,eq.symm⟩⟩
  have ne : d.bit x ≠ d.bit y := fun e => eq (Prod.ext he e)
  refine .inr ⟨ne, ?_⟩
  have ok := h.ends_edge x y
  unfold Arrow
  rw [d.symm y x]
  cases e : d.edge x y with
  | filler c =>
    obtain ⟨a,b⟩ := (h.filler _ _ _).mp e
    exact (eq (a.trans b.symm)).elim
  | plain a =>
    rw [e] at ok
    exact .inl (congrArg Edge.plain (show d.axis x = a from ok.1).symm)
  | arrow c =>
    rw [e] at ok
    have ax : d.axis x = c.1 := ok.1
    have ay : d.axis y = c.1 := ok.2
    by_cases b : d.bit x = c.2
    · exact .inr (.inl (congrArg Edge.arrow (Prod.ext ax b).symm))
    · have bit : d.bit y = c.2 := by
        cases hx : d.bit x <;> cases hy : d.bit y <;> cases hc : c.2 <;> simp_all
      exact .inr (.inr (congrArg Edge.arrow (Prod.ext ay bit).symm))
  | cell r k z =>
    rw [e] at ok
    simp only [permits] at ok
    unfold axis at he
    grind

theorem Base.arrow (h : d.Base m) {x y : V} (e : d.Arrow x y) :
    d.axis y = d.axis x ∧ d.bit y = !(d.bit x) ∧ x ≠ y := by
  have a := (h.ends_edge x y).2
  unfold Arrow at e
  rw [e] at a
  have ax : d.axis y = d.axis x := a
  have ne : d.color x ≠ d.color y := by
    intro eq
    have := (h.filler x y (d.color x)).mpr ⟨rfl,eq.symm⟩
    rw [e] at this
    contradiction
  have bit : d.bit y ≠ d.bit x := fun b => ne (Prod.ext ax.symm b.symm)
  exact ⟨ax, by grind, fun h => ne (congrArg _ h)⟩

theorem Base.orient (h : d.Base m) {x y : V} {c : Tag} (e : d.edge x y = .arrow c) :
    (d.color x = c ∧ d.Arrow x y) ∨ (d.color y = c ∧ d.Arrow y x) := by
  have ok := h.ends_edge x y
  rw [e] at ok
  rcases h.same (x := x) (y := y) ((show d.axis x = c.1 from ok.1).trans
    (show d.axis y = c.1 from ok.2).symm) with ⟨_,bad⟩ | ⟨_,plain|arr|arr⟩
  · rw [e] at bad; contradiction
  · rw [e] at plain; contradiction
  · exact .inl ⟨Edge.arrow.inj (arr.symm.trans e),arr⟩
  · exact .inr ⟨Edge.arrow.inj (arr.symm.trans ((d.symm _ _).trans e)),arr⟩

variable [Nonempty α]

theorem Base.mixed (h : d.Base m) {x y : V} (ne : d.axis x ≠ d.axis y) :
    d.edge x y = cross (d.axis x) (d.bit x) (d.bit y) (d.get x y) := by
  have ok := h.ends_edge x y
  unfold get cross axis bit
  unfold axis at ne
  cases e : d.edge x y <;> rw [e] at ok <;> simp only [permits] at ok <;> grind

theorem Base.row (h : d.Base m) {x y : V} (hx : d.axis x = false) (hy : d.axis y = true) :
    d.edge x y = .cell (d.bit x) (d.bit y) (d.get x y) := by
  have := h.mixed (x := x) (y := y) (by grind)
  rwa [hx] at this

end GraphCounting.Wilf.Diagonal.Drawing
