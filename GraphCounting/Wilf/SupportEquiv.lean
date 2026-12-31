module

public import GraphCounting.Wilf.SupportPlacement

/-! # Bijection between subset colourings and placed labellings

A positive-layer subset determines a numerical part and conversely.
The other numerical parts receive the unique auxiliary colour. This
is a counting bijection, so no enumeration of all colourings enters
the implementation.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open PrimeSearch

variable {V : Type} {n : ℕ} {A : Fin 4 → Type} [Unique (A 0)]
variable (e : Coordinates V n)

private theorem colour_at (a : Assignment V A) (x : LayerPart n) :
    ∃ b : Colour A, (x.val ∈ (lower n : Multiset ℕ) → b = ⟨0,default⟩) ∧
      ∀ j, ∀ hj : 0 < j, ∀ s : Cell V j, part e hj s = x → b = ⟨j,a j s⟩ := by
  by_cases h : ∃ j, ∃ hj : 0 < j, ∃ s : Cell V j, part e hj s = x
  · obtain ⟨j, hj, s, rfl⟩ := h
    exact ⟨⟨j,a j s⟩, fun h => (not_lower e hj s h).elim,
      fun _ _ _ he => colour_eq e a he.symm⟩
  · exact ⟨⟨0,default⟩, fun _ => rfl, fun j hj s he => (h ⟨j,hj,s,he⟩).elim⟩

variable [∀ j, Fintype (A j)]

theorem exists_placement (a : Assignment V A) : ∃ l, Agrees e a l := by
  choose l hl using colour_at e a
  have ok : placed n (tier A) (packLabel l) := by
    apply placed_of_tier
    intro j x hx
    rcases eq_or_ne j 0 with rfl | hj
    · exact congrArg Sigma.fst ((hl x).1 hx)
    · rw [pieces, ite_eq_right hj] at hx
      obtain ⟨s, hs⟩ := exists_part e (Fin.pos_of_ne_zero hj) hx
      exact congrArg Sigma.fst ((hl x).2 j (Fin.pos_of_ne_zero hj) s hs)
  exact ⟨⟨l,ok⟩, fun j hj s => (hl _).2 j hj s rfl⟩

theorem exists_assignment (l : Placed n A) : ∃ a, Agrees e a l := by
  have atCell (j : Fin 4) (s : Cell V j) :
      ∃ b : A j, ∀ hj : 0 < j, l.val (part e hj s) = ⟨j,b⟩ := by
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨default, fun h => (lt_irrefl _ h).elim⟩
    · have same : ∀ c : Colour A, c.1 = j → ∃ b : A j, c = ⟨j,b⟩ := by
        rintro ⟨k,b⟩ h
        change k = j at h
        subst k
        exact ⟨b,rfl⟩
      obtain ⟨b,h⟩ := same _ (placed_part e l (Fin.pos_of_ne_zero hj) s)
      exact ⟨b,fun _ => h⟩
  choose a ha using atCell
  exact ⟨a,fun j hj s => ha j s hj⟩

noncomputable def withCoordinates (A : Fin 4 → Type) [∀ j, Fintype (A j)] [Unique (A 0)]
    (e : Coordinates V n) : Assignment V A ≃ Placed n A where
  toFun a := (exists_placement e a).choose
  invFun l := (exists_assignment e l).choose
  left_inv a := Agrees.unique_assignment e (exists_assignment e _).choose_spec
    (exists_placement e a).choose_spec
  right_inv l := Agrees.unique_label e (exists_placement e _).choose_spec
    (exists_assignment e l).choose_spec

theorem agrees_withCoordinates (a : Assignment V A) :
    Agrees e a (withCoordinates A e a) := (exists_placement e a).choose_spec

noncomputable def placedEquiv [Fintype V] (A : Fin 4 → Type) [∀ j, Fintype (A j)]
    [Unique (A 0)] (hn : 0 < n) (size : Fintype.card V = n) :
    Assignment V A ≃ Placed n A := withCoordinates A (coordinates hn size)

end GraphCounting.Wilf.Support
