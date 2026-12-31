module

public import GraphCounting.Wilf.DegreeReserveUnrank
public import GraphCounting.Wilf.DegreeReserveSearch
public import GraphCounting.Wilf.DegreeLayoutFloor
public import GraphCounting.Wilf.DegreeReflectionInjection

/-! # The injection into integer positions (Lemma 12.1)

Use the strip tables in both directions. Save the starting degrees
as digits in base n. On inversion, check the digits, restore by reverse
reflection, then test the full forward map including the floor address.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Insertion Insertion.Strip Layout Reflection
open scoped Classical

variable {n s T a k d : ℕ} {m : ℕ} {S : Finset ℕ} (p : Params n s T a k d)
    (hk : k ∈ S) (hd : d ∈ S) (bound : ∀ r ∈ S, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))
    (size : ∑ i, beta n s T k d i = 2*m)

def ranks (S : Finset ℕ) : p.Rankings S :=
  fun P => ranking S P p.initial (lt_of_lt_of_le (show 0 < 2 by decide) p.height)

def message (g : FixedSize T m) : Params.Message n s T k d :=
  let w := Reflection.store (balanced _ _ _) size g
  (w.1, fun i => Fin.castLE (by have := p.size; omega) (w.2 i))

def address (g : FixedSize T m) : Upper.Floor n a k S :=
  p.store (ranks p S) hk hd bound capacity (message p size g)

theorem size_of_degrees {G : SimpleGraph (Fin T)} {u : Profile T}
    (h : degrees G = u) (total : ∑ i, u i = 2*m) : G.edgeFinset.card = m := by
  have eq : ∑ i, degrees G i = 2*m := by rw [h,total]
  change ∑ i, G.degree i = _ at eq
  rw [G.sum_degrees_eq_twice_card_edges] at eq
  omega

def readGraph (z : Upper.Floor n a k S) : Option (FixedSize T m) := do
  let (H,j) ← p.read (ranks p S) z
  let original := fun i => (j i).val
  if test : (∀ i, original i < T) ∧ ∑ i, original i = 2*m then
    let G := recover (beta n s T k d) original H
    if h : degrees G = original then some ⟨G,size_of_degrees h test.2⟩ else none
  else none

theorem read_address (g : FixedSize T m) :
    readGraph p (address p hk hd bound capacity size g) = some g := by
  have ok : (∀ i, degrees g.val i < T) ∧ ∑ i, degrees g.val i = 2*m :=
    ⟨fun i => (digits g.val i).isLt,(fixed_mass size g).trans size⟩
  rw [readGraph,address,p.read_store]
  change (if test : (∀ i, degrees g.val i < T) ∧ ∑ i, degrees g.val i = 2*m then
    let G := recover (beta n s T k d) (degrees g.val) (forward (beta n s T k d) g.val)
    if h : degrees G = degrees g.val then some ⟨G,size_of_degrees h test.2⟩ else none
    else none : Option (FixedSize T m)) = _
  have hb : Balanced (beta n s T k d) := balanced _ _ _
  simp only [dite_eq_left ok,recover_forward hb (fixed_mass size g),dite_true]

def injection : FixedSize T m ↪ Upper.Floor n a k S where
  toFun := address p hk hd bound capacity size
  inj' := by
    intro g h eq
    have e := read_address p hk hd bound capacity size g
    rw [eq,read_address] at e
    exact Option.some.inj e.symm

def inverse (z : Upper.Floor n a k S) : Option (FixedSize T m) := do
  let g ← readGraph p z
  if address p hk hd bound capacity size g = z then some g else none

theorem inverse_injection (g : FixedSize T m) :
    inverse p hk hd bound capacity size (injection p hk hd bound capacity size g) = some g := by
  change inverse _ _ _ _ _ _ (address p hk hd bound capacity size g) = _
  simp [inverse,read_address]

theorem inverse_eq (z : Upper.Floor n a k S) (g : FixedSize T m) :
    inverse p hk hd bound capacity size z = some g ↔
      injection p hk hd bound capacity size g = z := by
  constructor
  · rw [inverse]
    cases readGraph p z with
    | none => simp
    | some G =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      next eq => exact fun h => (Option.some.inj h) ▸ eq
      next => simp
  · rintro rfl
    exact inverse_injection _ _ _ _ _ _ _

end GraphCounting.Wilf.Degrees.Reserve
