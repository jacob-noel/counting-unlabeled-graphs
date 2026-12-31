module

public import GraphCounting.Wilf.DegreeLeaves
public import Mathlib.Data.Finset.Sort

/-! # Reading the canonical adjacency matrix in §11.1

List the nonleaves in increasing order. Their induced graph gives the
transformed matrix. The drop in each vertex degree recovers its color,
so the same complement mask inverts the transformation.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Bounded

open Finset
open scoped Classical

variable {m n : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Bool}
  {C : SimpleGraph (Fin m)}

def nonleaves (C : SimpleGraph (Fin m)) : Finset (Fin m) :=
  univ.filter fun v => C.degree v ≠ 1

def stripped (C : SimpleGraph (Fin m)) (h : (nonleaves C).card = n) : SimpleGraph (Fin n) :=
  C.comap ((nonleaves C).orderEmbOfFin h)

def readPaint (C : SimpleGraph (Fin m)) (h : (nonleaves C).card = n) (i : Fin n) : Bool :=
  decide (C.degree ((nonleaves C).orderEmbOfFin h i) - (stripped C h).degree i = 3)

/-- Decode on the prescribed number of vertices. The default case
is unreachable on a canonical labeling of an encoded graph. -/
def decode (n : ℕ) (C : SimpleGraph (Fin m)) : SimpleGraph (Fin n) :=
  if h : (nonleaves C).card = n then transform (readPaint C h) (stripped C h) else ⊥

private theorem root_mem (e : attached c G ≃g C) (i : Fin n) :
    e (.inl i) ∈ nonleaves C := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [e.degree_eq,at_root]
  unfold leaves
  split <;> omega

/-- The isomorphism with the attached graph identifies its old
vertices with exactly the nonleaves, regardless of their order. -/
private def roots (e : attached c G ≃g C) : Fin n ≃ ↥(nonleaves C) :=
  Equiv.ofBijective (fun i => ⟨e (.inl i),root_mem e i⟩) (by
    constructor
    · intro i j eq
      exact Sum.inl.inj (e.injective (congrArg Subtype.val eq))
    · intro v
      obtain ⟨i|w,h⟩ := e.surjective v.val
      · exact ⟨i,Subtype.ext h⟩
      · have ne := (mem_filter.mp v.property).2
        rw [← h,e.degree_eq,at_leaf] at ne
        exact (ne rfl).elim)

theorem nonleaves_card (e : attached c G ≃g C) : (nonleaves C).card = n := by
  simpa using (Fintype.card_congr (roots e)).symm

/-- The induced graph in the chosen order comes with the correct
colors in that same order. -/
theorem stripped_spec (e : attached c G ≃g C) (h : (nonleaves C).card = n) :
    ∃ f : G ≃g stripped C h, ∀ i, readPaint C h (f i) = c i := by
  let order := (nonleaves C).orderIsoOfFin h
  let p := (roots e).trans order.toEquiv.symm
  have read (i : Fin n) : (nonleaves C).orderEmbOfFin h (p i) = e (.inl i) :=
    congrArg Subtype.val (order.apply_symm_apply (roots e i))
  let f : G ≃g stripped C h := {
    toEquiv := p
    map_rel_iff' := by
      intro i j
      rw [stripped,SimpleGraph.comap_adj,read,read,e.map_adj_iff]
      rfl }
  refine ⟨f,fun i => ?_⟩
  have vertex : (nonleaves C).orderEmbOfFin h (f i) = e (.inl i) := read i
  rw [readPaint,vertex,e.degree_eq,at_root,f.degree_eq,Nat.add_sub_cancel_left]
  cases c i <;> decide

theorem decode_spec (e : encode G ≃g C) : Nonempty (G ≃g decode n C) := by
  have h := nonleaves_card e
  obtain ⟨f,same⟩ := stripped_spec e h
  have iso := relabel f same
  rw [recover] at iso
  rw [decode,dite_eq_left h]
  exact ⟨iso⟩

end GraphCounting.Wilf.Degrees.Bounded

#print axioms GraphCounting.Wilf.Degrees.Bounded.decode_spec
