module

public import GraphCounting.Wilf.DegreeLayoutRecord
public import GraphCounting.Wilf.DegreeReserveFloor
public import GraphCounting.Wilf.InsertionUpper

/-! # The identity part of Table 11.1

The representative at the identity shape is forced. This allows a
single transport from positions with a concrete identity side rule to
the dependent indices used by the table.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Layout

open Finset Insertion Insertion.Strip LocalDivision.Unrestricted
open scoped Classical

variable {n a k : ℕ} {S : Finset ℕ} {σ : Equiv.Perm (Fin n)}

def oneShape (n : ℕ) : Shape n :=
  ⟨fullType (1 : Equiv.Perm (Fin n)),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem representative (n : ℕ) : Table.rep (oneShape n) = 1 := by
  have size := Membership.card_fullType (oneShape n).property
  rw [show Membership.M n (oneShape n).val = 1 from Reserve.identity_mass n] at size
  exact (card_le_one.mp size.le) _ (mem_filter.mpr ⟨mem_univ _,Table.type_rep _⟩)
    _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

abbrev Positions (side : Cycles σ → Bool) (a k : ℕ) (S : Finset ℕ) :=
  Σ P : {P : Pattern side a // patternCost P ≤ n*k}, Fin (input S P.val / n.factorial)

def inTable (shape : Shape n) (rep : Table.rep shape = σ) (side : Cycles σ → Bool) :
    Positions side a k S ↪ Upper.Floor n a k S := by
  subst σ
  refine ⟨fun p => ⟨⟨⟨shape,side⟩,p.1⟩,p.2⟩,?_⟩
  rintro ⟨P,i⟩ ⟨Q,j⟩ eq
  have e : (⟨⟨shape,side⟩,P⟩ : Table.Start n a k) = ⟨⟨shape,side⟩,Q⟩ :=
    (Sigma.mk.inj eq).1
  cases e
  exact congrArg (Sigma.mk _) (eq_of_heq (Sigma.mk.inj eq).2)

/-- Type and side checks precede unranking. -/
def readAt (shape : Shape n) (rep : Table.rep shape = σ) (side : Cycles σ → Bool) :
    Upper.Floor n a k S → Option (Positions side a k S) := by
  subst σ
  exact fun ⟨⟨b,P⟩,i⟩ =>
    if h : b = (⟨shape,side⟩ : Table.Sides n) then
      some (Eq.ndrec (motive := fun b : Table.Sides n => Positions b.2 a k S) ⟨P,i⟩ h)
    else none

theorem read_inTable (shape : Shape n) (rep : Table.rep shape = σ) (side : Cycles σ → Bool)
    (x : Positions side a k S) :
    readAt shape rep side (inTable shape rep side x) = some x := by
  subst σ
  rcases x with ⟨P,i⟩
  unfold readAt inTable
  exact dite_eq_left rfl

def identityFloor (side : Cycles (1 : Equiv.Perm (Fin n)) → Bool) :
    Positions side a k S ↪ Upper.Floor n a k S :=
  inTable (oneShape n) (representative n) side


namespace Params

open Reserve

variable {s T d : ℕ} (p : Params n s T a k d)

abbrev Rankings (p : Params n s T a k d) (S : Finset ℕ) :=
  ∀ P : Pattern (side n d) a, Rank S P p.initial

abbrev Message (n s T k d : ℕ) :=
  Reflection.Target (beta n s T k d) × (Fin T → Fin n)

def read (rank : p.Rankings S) (z : Upper.Floor n a k S) :
    Option (SimpleGraph (Fin T) × (Fin T → Fin n)) := do
  let u ← readAt (oneShape n) (representative n) (side n d) z
  decode (by have := p.height; omega) (by have := p.size; omega) p.middle
    (rank u.1.val) u.2

variable (rank : p.Rankings S) (hk : k ∈ S) (hd : d ∈ S)
    (bound : ∀ r ∈ S, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))

def passes (H : Reflection.Target (beta n s T k d)) :
    Passing S (p.record H.val).1 :=
  ⟨(p.record H.val).2,p.ok H.val hk hd H.property⟩

/-- The position has quotient given by the rank of later assignments
and remainder given by the n-ary degree vector. -/
def store (m : Message n s T k d) : Upper.Floor n a k S :=
  let P := (p.record m.1.val).1
  let f := p.passes hk hd m.1
  identityFloor (side n d) ⟨⟨P,retained bound f⟩,
    position (rank P) f (p.enough m.1.val) (by rw [p.initial_card]; exact capacity) m.2⟩

theorem read_store (m : Message n s T k d) :
    p.read rank (p.store rank hk hd bound capacity m) = some (m.1.val,m.2) := by
  unfold read store identityFloor
  simp only [read_inTable, Option.bind_some, Option.bind_eq_bind]
  erw [decode_position _ _ p.clear]
  exact congrArg (fun H => some (H,m.2)) (p.recover m.1.val)

def floor : Message n s T k d ↪ Upper.Floor n a k S where
  toFun := p.store rank hk hd bound capacity
  inj' := by
    intro m m' eq
    have h := p.read_store rank hk hd bound capacity m
    rw [eq,p.read_store] at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj h.symm)
    exact Prod.ext (Subtype.ext h₁) h₂

end Params

end GraphCounting.Wilf.Degrees.Layout
