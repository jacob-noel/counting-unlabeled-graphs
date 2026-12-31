module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Recovering both paths from the diagonal, §6.2

The signs rule out a directed cycle. In an acyclic union of paths the
number of predecessors increases on each arrow. Summing these increases
counts the two ends still exposed after the matching tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Diagonal

open Finset

variable {V E : Type} [DecidableEq V] {m : ℕ}

structure Chain (s : Finset V) (edges : Finset E) (src dst : E → V) : Prop where
  source : ∀ e ∈ edges, src e ∈ s
  target : ∀ e ∈ edges, dst e ∈ s
  outgoing : Set.InjOn src edges
  incoming : Set.InjOn dst edges
  size : edges.card + 1 = s.card

private theorem omitted {s : Finset V} {edges : Finset E}
    {f : E → V} (into : ∀ e ∈ edges, f e ∈ s)
    (inj : Set.InjOn f edges) (size : edges.card + 1 = s.card) (r : V → ℕ) :
    ∃ a ∈ s, (∑ e ∈ edges, r (f e)) + r a = ∑ v ∈ s, r v ∧
      ∀ i ∈ s, i ≠ a → ∃ e ∈ edges, f e = i := by
  have sub : edges.image f ⊆ s := image_subset_iff.mpr into
  have one : (s \ edges.image f).card = 1 := by
    rw [card_sdiff_of_subset sub, card_image_of_injOn inj, ← size]
    omega
  obtain ⟨a, ha⟩ := card_eq_one.mp one
  have ha' : a ∈ s \ edges.image f := by rw [ha]; simp
  refine ⟨a, (mem_sdiff.mp ha').1, ?_, ?_⟩
  · rw [← sum_sdiff sub (f := r), ha, sum_singleton, sum_image inj, add_comm]
  · intro i hi ne
    apply mem_image.mp
    by_contra miss
    have := mem_sdiff.mpr ⟨hi, miss⟩
    rw [ha, mem_singleton] at this
    contradiction

variable {s : Finset V} {edges : Finset E} {src dst : E → V}

/-- The first and last ranks can differ by at most m−1. Summing the
strict increments over all m−1 arrows leaves only those two ranks. -/
theorem Chain.ranks (c : Chain s edges src dst) (size : s.card = m)
    (r : V → ℕ) (bound : ∀ v ∈ s, r v < m)
    (inc : ∀ e ∈ edges, r (src e) < r (dst e)) :
    (∀ e ∈ edges, r (src e) + 1 = r (dst e)) ∧
    ∃ p : Fin m → V, Function.Injective p ∧
      (∀ i, p i ∈ s) ∧ (∀ i, r (p i) = i.val) ∧
      (∀ v ∈ s, ∃ i, p i = v) ∧
      ∀ i j, i.val + 1 = j.val → ∃ e ∈ edges, src e = p i ∧ dst e = p j := by
  obtain ⟨a, ha, last, out⟩ := omitted c.source c.outgoing c.size r
  obtain ⟨b, hb, first, _⟩ := omitted c.target c.incoming c.size r
  have le (e : E) (he : e ∈ edges) : r (src e)+1 ≤ r (dst e) := inc e he
  have sum := sum_le_sum le
  have expand : (∑ e ∈ edges, (r (src e)+1)) = (∑ e ∈ edges, r (src e)) + edges.card := by
    simp [sum_add_distrib]
  rw [expand] at sum
  have n := c.size.trans size
  have endBound := bound a ha
  have step := (sum_eq_sum_iff_of_le le).mp (by rw [expand]; omega)
  have next (v : V) (hv : v ∈ s) (h : r v + 1 < m) : ∃ e ∈ edges, src e = v :=
    out v hv (by rintro rfl; omega)
  have all (k : ℕ) (hk : k < m) : ∃ v ∈ s, r v = k := by
    induction k with
    | zero => exact ⟨b, hb, by omega⟩
    | succ k ih =>
      obtain ⟨v,hv,hk'⟩ := ih (by omega)
      obtain ⟨e,he,rfl⟩ := next v hv (by omega)
      exact ⟨dst e, c.target e he, (step e he).symm.trans (congrArg Nat.succ hk')⟩
  choose p mem rank using fun i : Fin m => all i i.isLt
  have inj : Function.Injective p := by
    intro i j eq
    apply Fin.ext
    rw [← rank, ← rank, eq]
  have cover : univ.image p = s := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => mem i))
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, size]
  have hit (v : V) (hv : v ∈ s) : ∃ i, p i = v := by
    simpa using (show v ∈ univ.image p from cover.symm ▸ hv)
  refine ⟨step, p, inj, mem, rank, hit, fun i j eq => ?_⟩
  obtain ⟨e,he,hs⟩ := next (p i) (mem i) (by rw [rank, eq]; exact j.isLt)
  obtain ⟨l,hl⟩ := hit (dst e) (c.target e he)
  have lh := step e he
  rw [hs, ← hl, rank, rank, eq] at lh
  exact ⟨e, he, hs, hl.symm.trans (congrArg p (Fin.ext lh.symm))⟩

def sign (i j : Fin m) : Fin 3 := if i < j then 0 else if i = j then 1 else 2

theorem down (i k j : Fin m) (h : i ≤ k) : sign i j ≤ sign k j := by
  unfold sign
  split_ifs <;> omega

theorem right (i k j : Fin m) (h : k ≤ j) : sign i j ≤ sign i k := by
  unfold sign
  split_ifs <;> omega

/-- Two reversed zeros would force opposite strict signs at the corner
of their rectangle. Thus the zero matching is the identity. -/
theorem unique_sign {f : Fin m → Fin m → Fin 3} (p : Equiv.Perm (Fin m))
    (zero : ∀ i j, f i j = 1 ↔ p i = j)
    (rows : ∀ i k j, i.val+1 = k.val → f i j ≤ f k j)
    (cols : ∀ i k j, k.val+1 = j.val → f i j ≤ f i k) : f = sign := by
  have mono (j) : Monotone (fun i => f i j) := by
    intro i k le
    change f i j ≤ f k j
    induction h : k.val-i.val generalizing i with
    | zero => rw [show i = k by omega]
    | succ d ih =>
      let i' : Fin m := ⟨i.val+1, by omega⟩
      exact le_trans (rows i i' j rfl) (@ih i' (by change i.val+1 ≤ k.val; omega) (by dsimp [i']; omega))
  have anti (i) : Antitone (f i) := by
    intro k j le
    induction h : j.val-k.val generalizing k with
    | zero => rw [show k = j by omega]
    | succ d ih =>
      let k' : Fin m := ⟨k.val+1, by omega⟩
      exact le_trans (@ih k' (by change k.val+1 ≤ j.val; omega) (by dsimp [k']; omega)) (cols i k k' rfl)
  have sorted : StrictMono p := by
    intro i k lt
    by_contra! rev
    have hi := (zero i (p i)).mpr rfl
    have hk := (zero k (p k)).mpr rfl
    have eq := le_antisymm ((anti k rev).trans hk.le) (hi.ge.trans (mono (p i) lt.le))
    exact lt.ne (p.injective ((zero _ _).mp eq).symm)
  have same : ∀ i, p i = i := fun i => congrFun sorted.eq_id i
  simp only [same] at zero
  funext i j
  have here := (zero i i).mpr rfl
  unfold sign
  split_ifs with h e
  · have le := anti i h.le
    have ne := mt (zero i j).mp h.ne
    omega
  · exact (zero i j).mpr e
  · have le := anti i (le_of_not_gt h)
    have ne := mt (zero i j).mp e
    omega

end GraphCounting.Wilf.Diagonal
