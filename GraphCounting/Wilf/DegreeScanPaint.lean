module

public import GraphCounting.Wilf.DegreeScanSlots
import Mathlib.Data.List.GetD

/-! # Replacing the assignments of the later stars

For an unordered pair the smaller endpoint determines the row block,
and the larger is the column. A successful lookup in the scan tells
which digit of the new word supplies the marked row. Pairs outside the
scan retain their old adjacency.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Reflection.Machine

def paintEntry (a : ℕ) (xs : List (ℕ × ℕ)) (G : Board) (w : List ℕ) (u v : ℕ) : Bool :=
  let pos := xs.idxOf (u/a,v)
  if pos < xs.length then decide (u%a = w.getD pos 0)
  else Reflection.Machine.read G u v

def paint (n s a d : ℕ) (G : Board) (w : List ℕ) : Board :=
  let xs := scan n s a d G
  make n fun i j => paintEntry a xs G w (min i j) (max i j)

section Correctness

open scoped Classical

variable {n s T a k d : ℕ} (p : Layout.Params n s T a k d)
  {P : Pattern (Layout.side n d) a} (f g : Assignment P)

private theorem slot_lookup (u : Slot P p.initial) :
    ((slots P p.initial).map (fun v => (g v.1.val v.2).val)).getD
      (((slots P p.initial).map tag).idxOf (tag u)) 0 = (g u.1.val u.2).val := by
  have lt := List.idxOf_lt_length_of_mem
    (List.mem_map_of_mem (f := tag) (show u ∈ slots P p.initial by simp [slots]))
  have e := List.getElem_idxOf lt
  rw [List.getElem_map] at e
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using lt),
    List.getElem_map, tag_inj p e]

include p in
/-- The endpoints of a strip cell are already in increasing order. -/
private theorem cell_endpoints {x y : Fin n} (lt : x < y)
    (B : Block (Layout.side n d) a) (c : Column B) (i : Fin a)
    (h : pairClass 1 x y lt.ne = cellOrbit (⟨B,c⟩,i)) :
    x = vertex B i ∧ y = c.val := by
  obtain ⟨t,e⟩ := (pairClass_eq_iff lt.ne (cells_ne B c i)).mp h
  simp only [one_pow,Equiv.Perm.one_apply] at e
  rcases e with good | ⟨hx,hy⟩
  · exact good
  · have later := (p.column_iff B c.val).mp ⟨c,rfl⟩
    rw [hx,hy] at lt
    change c.val.val < (vertex B i).val at lt
    rw [p.block_label] at lt
    rw [Nat.mul_succ] at later
    omega

private theorem off_scan (same : ∀ B ∈ p.initial, f B = g B)
    {x y : Fin n} (le : x ≤ y)
    (miss : (x.val/a,y.val) ∉ (slots P p.initial).map tag) :
    (realize (Layout.side n d) a ⟨P,f⟩).val.Adj x y ↔
      (realize (Layout.side n d) a ⟨P,g⟩).val.Adj x y := by
  rcases le.eq_or_lt with rfl | lt
  · simp
  let o := pairClass 1 x y lt.ne
  change orbitBits (realize (Layout.side n d) a ⟨P,f⟩) o ↔
    orbitBits (realize (Layout.side n d) a ⟨P,g⟩) o
  rw [orbit_bits,orbit_bits]
  by_cases inside : o ∈ Set.range (cellOrbit (side := Layout.side n d) (a := a))
  · obtain ⟨⟨⟨B,c⟩,i⟩,e⟩ := inside
    rw [← e,bits_cell,bits_cell]
    change (i ∈ mask P f B c ↔ B.1 = false) ↔ (i ∈ mask P g B c ↔ B.1 = false)
    by_cases early : B ∈ p.initial
    · simp only [mask,same B early]
    cases hs : P.1 B c with
    | some m => rw [mask_full f B hs,mask_full g B hs]
    | none =>
      obtain ⟨hx,hy⟩ := cell_endpoints p lt B c i e.symm
      let u : Slot P p.initial := ⟨⟨B,early⟩,⟨c,hs⟩⟩
      exfalso
      apply miss
      have pos : 0 < a := Nat.zero_lt_of_lt i.isLt
      rw [hx,hy,p.block_label,Nat.mul_add_div pos,Nat.div_eq_of_lt i.isLt,Nat.add_zero]
      exact List.mem_map_of_mem (f := tag) (show u ∈ slots P p.initial by simp [slots])
  · exact (bits_outside _ ⟨o,inside⟩).trans (bits_outside ⟨P,g⟩ ⟨o,inside⟩).symm

private theorem at_slot (u : Slot P p.initial) {x y : Fin n}
    (e : tag u = (x.val/a,y.val)) :
    (realize (Layout.side n d) a ⟨P,g⟩).val.Adj x y ↔
      x.val%a = (g u.1.val u.2).val := by
  obtain ⟨hb,hc⟩ := Prod.mk.inj e
  have pos : 0 < a := by have := p.height; omega
  let i : Fin a := ⟨x.val%a,Nat.mod_lt _ pos⟩
  have hx : x = vertex u.1.val i := by
    apply Fin.ext
    rw [p.block_label,hb]
    exact (Nat.div_add_mod _ _).symm
  have hy : y = u.2.val.val := Fin.ext hc.symm
  rw [hx,hy]
  change orbitBits (realize (Layout.side n d) a ⟨P,g⟩)
    (cellOrbit (⟨u.1.val,u.2.val⟩,i)) ↔ _
  rw [orbit_bits,bits_cell]
  change (i ∈ mask P g u.1.val u.2.val ↔ u.1.val.1 = false) ↔ _
  rw [mask_star,mem_singleton,iff_true_intro (p.block_low u.1.val),iff_true,← hx]
  exact Fin.ext_iff

private theorem paint_ordered (same : ∀ B ∈ p.initial, f B = g B)
    {x y : Fin n} (le : x ≤ y) :
    paintEntry a ((slots P p.initial).map tag) (drawing ⟨P,f⟩)
      ((slots P p.initial).map fun v => (g v.1.val v.2).val) x.val y.val =
      decide ((realize (Layout.side n d) a ⟨P,g⟩).val.Adj x y) := by
  simp only [paintEntry,List.idxOf_lt_length_iff]
  split
  next hit =>
    obtain ⟨u,_,e⟩ := List.mem_map.mp hit
    rw [← e,slot_lookup p g u]
    exact decide_eq_decide.mpr (at_slot p g u e).symm
  next miss =>
    rw [drawing,read_board]
    exact decide_eq_decide.mpr (off_scan p f g same le miss)

theorem paint_eq (same : ∀ B ∈ p.initial, f B = g B) :
    paint n s a d (drawing ⟨P,f⟩)
      ((slots P p.initial).map (fun u => (g u.1.val u.2).val)) = drawing ⟨P,g⟩ := by
  rw [paint,scan_eq p]
  apply make_eq
  intro i j
  rcases le_total i j with le | le
  · rw [min_eq_left (show i.val ≤ j.val from le),max_eq_right (show i.val ≤ j.val from le)]
    exact paint_ordered p f g same le
  · rw [min_eq_right (show j.val ≤ i.val from le),max_eq_left (show j.val ≤ i.val from le)]
    refine (paint_ordered p f g same le).trans ?_
    exact decide_eq_decide.mpr (SimpleGraph.adj_comm _ _ _)

end Correctness
end GraphCounting.Wilf.Degrees.Reserve.Machine
