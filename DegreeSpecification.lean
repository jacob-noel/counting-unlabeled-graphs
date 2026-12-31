module

public import Specification
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic

/-! # Degree restrictions on the same graph quotient

A class passes a degree test if every vertex of every representative
passes it. This definition requires no choice of canonical representative.
-/

@[expose] public section

namespace UnlabelledGraphs

open scoped Classical

noncomputable def degreeCount (n : ℕ) (allowed : ℕ → Prop) : ℕ :=
  Nat.card {q : Quotient (isomorphism n) //
    ∀ G : SimpleGraph (Fin n), Quotient.mk _ G = q → ∀ v, allowed (G.degree v)}

/-- The order is the length of the input. Bit d permits degree d. -/
noncomputable def R (mask : List Bool) : ℕ :=
  degreeCount mask.length (fun d => mask[d]? = some true)

noncomputable def regular (p : ℕ × ℕ) : ℕ := degreeCount p.1 (· = p.2)
noncomputable def maximumDegree (p : ℕ × ℕ) : ℕ := degreeCount p.1 (· ≤ p.2)
noncomputable def noIsolates (n : ℕ) : ℕ := degreeCount n (0 < ·)

/-- Section 1.2, with the second coordinate giving the offset on the diagonal. -/
def pair (n k : ℕ) : ℕ := (n + k + 1).choose 2 + k

end UnlabelledGraphs
