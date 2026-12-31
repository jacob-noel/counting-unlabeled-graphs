module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-! # Counting unlabelled graphs

The input is a word of n ones. CSLib's `encUnary` encodes the input
and each query in this form. `encNat` encodes a result in binary.
-/

@[expose] public section

namespace UnlabelledGraphs

open Cslib Cslib.Encoding Cslib.Complexity Turing Turing.MultiTapeTM

/-- Two simple graphs represent the same object precisely when they are isomorphic. -/
def isomorphism (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := {
    refl := fun _ => ⟨SimpleGraph.Iso.refl⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩
  }

noncomputable def u (n : ℕ) : ℕ := Nat.card (Quotient (isomorphism n))

abbrev SharpP₁ := SharpP encUnary

def FP₁ : Set (ℕ → ℕ) := {f | ComputableInPolyTime f encUnary encNat}

/-- The query list depends only on n. Each reply has polynomially many
bits in n. The decoder receives n and the replies in query order. -/
def Reduces (f g : ℕ → ℕ) : Prop :=
  ∃ (queries : ℕ → List ℕ) (decode : ℕ × List ℕ → ℕ) (p : Polynomial ℕ),
    ComputableInPolyTime queries encUnary (encList encUnary) ∧
    ComputableInPolyTime decode (encProd encUnary (encList encNat)) encNat ∧
    (∀ n, ∀ q ∈ queries n, (encNat (g q)).length ≤ p.eval n) ∧
    ∀ n, decode (n, (queries n).map g) = f n

/-- A Wilfian formula of type W1 uses a single deterministic machine
with a polynomial time bound in the number of vertices. -/
def W1 (f : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (machine : MultiTapeTM k Bool Q)
    (time : ℕ → ℕ), PolynomiallyBounded time ∧ ∀ n,
      let result := machine.runFrom (machine.initCfg (List.replicate n true)) (time n)
      result.state = none ∧ result.output = (f n).bits

end UnlabelledGraphs
