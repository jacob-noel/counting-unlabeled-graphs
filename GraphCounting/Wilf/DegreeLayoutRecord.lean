module

public import GraphCounting.Wilf.DegreeLayoutBlocks

/-! # Realizing the initial-strip reservation

The identity realization of the prescribed graph has the right sides
and gives back the middle graph on restriction. The explicit slots in
each initial block are distinct stars assigned to the desired row.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Layout.Params

open Finset Insertion Insertion.Strip Insertion.Cost
open scoped Classical

variable {n s T a k d : ℕ} (p : Params n s T a k d) (H : SimpleGraph (Fin T))

def record : Record (side n d) a :=
  (realize (side n d) a).symm ⟨p.graph H, fun _ _ => Iff.rfl⟩

theorem restore : (realize (side n d) a (p.record H)).val = p.graph H :=
  congrArg Subtype.val ((realize (side n d) a).apply_symm_apply _)

theorem recover : (realize (side n d) a (p.record H)).val.comap p.middle = H := by
  rw [p.restore,p.graph_middle]

theorem ok {S : Finset ℕ} (hk : k ∈ S) (hd : d ∈ S)
    (deg : Reflection.degrees H = beta n s T k d) :
    ∀ c, cycleDegree (realize (side n d) a (p.record H)).val c ∈ sideSet n S (side n d c) := by
  apply (cycle_passes (realize (side n d) a (p.record H)).property _ _).mpr
  intro i
  rw [p.restore,side_at]
  have low : high n k = false := by
    rw [high,decide_eq_false_iff_not]
    have := p.mid
    omega
  obtain ⟨(j|j)|j,rfl⟩ := p.labels.surjective i
  · change (p.graph H).degree (p.start j) ∈ sideSet n S (decide ((p.start j).val = _ ∧ _))
    rw [p.degree_start,sideSet,mem_filter]
    refine ⟨hk,?_⟩
    rw [low,eq_comm]
    apply decide_eq_false
    have h₁ := p.start_val j
    have := p.size
    omega
  · change (p.graph H).degree (p.middle j) ∈ sideSet n S (decide ((p.middle j).val = _ ∧ _))
    rw [p.degree_middle H deg,sideSet,mem_filter]
    refine ⟨hk,?_⟩
    rw [low,eq_comm]
    apply decide_eq_false
    have h₁ := p.middle_val j
    have := p.size
    omega
  · rw [Subsingleton.elim j 0]
    change (p.graph H).degree p.lastVertex ∈ sideSet n S (decide (p.lastVertex.val = _ ∧ _))
    rw [p.degree_last,sideSet,mem_filter]
    simp [hd,high,p.last_val]

variable {B : Block (side n d) a} (h : B ∈ p.initial)

include h

theorem mask_iff (v : Fin T) (i : Fin a) :
    i ∈ mask (p.record H).1 (p.record H).2 B (p.column h v) ↔
      marked ((a*B.2.val+i.val)*q n k d) (q n k d) v := by
  have adj : (p.graph H).Adj (vertex B i) (p.middle v) ↔
      (i ∈ mask (p.record H).1 (p.record H).2 B (p.column h v) ↔ B.1 = false) := by
    rw [← p.restore H]
    change orbitBits (realize (side n d) a (p.record H)) (cellOrbit (⟨B,p.column h v⟩,i)) ↔ _
    rw [orbit_bits,bits_cell]
  rw [iff_true_intro (p.initial_low h),iff_true] at adj
  let j : Fin s := ⟨(vertex B i).val,p.earlier h i⟩
  have start : p.start j = vertex B i := Fin.ext rfl
  rw [← adj,← start,p.start_middle]
  change marked ((vertex B i).val*q n k d) _ v ↔ _
  rw [low_vertex B (p.initial_low h)]

def chosen (i : Fin a) (j : Fin (k/2)) :=
  selected p.positive (a*B.2.val*q n k d) (q n k d) i j

theorem chosen_mask (i : Fin a) (j : Fin (k/2)) :
    mask (p.record H).1 (p.record H).2 B (p.column h (p.chosen (B := B) i j)) = {i} := by
  ext r
  rw [p.mask_iff H h,mem_singleton,Nat.add_mul]
  exact Layout.singleton p.positive _ p.supply.1 p.q_fit p.supply.2 i j r

def star (h : B ∈ p.initial) (i : Fin a) (j : Fin (k/2)) : Stars (p.record H).1 B :=
  ⟨p.column h (p.chosen (B := B) i j), by
    rw [← symbol_mask _ (p.record H).2, p.chosen_mask H h]
    simp [symbol]⟩

theorem assigned (i : Fin a) (j : Fin (k/2)) :
    (p.record H).2 B (p.star H h i j) = i := by
  apply singleton_inj.mp
  rw [← mask_star (p.record H).2 B (p.star H h i j)]
  exact p.chosen_mask H h i j

omit h in
theorem enough : ∀ B ∈ p.initial, ∀ i, k/2 ≤ hits ((p.record H).2 B) i := by
  intro B h i
  rw [hits, ← Fintype.card_fin (k/2), ← card_univ]
  apply card_le_card_of_injOn (p.star H h i)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,p.assigned H h i j⟩
  · intro j _ l _ eq
    have same := congrArg (fun v : Stars (p.record H).1 B => v.val.val) eq
    exact selected_injective p.positive (a*B.2.val*q n k d) p.supply.1 p.q_fit p.supply.2 i
      (p.middle.injective same)

end GraphCounting.Wilf.Degrees.Layout.Params
