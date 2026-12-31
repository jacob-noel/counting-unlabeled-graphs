module

public import GraphCounting.Wilf.FamilyBatch
public import GraphCounting.TableHard

/-! # Counting by an incidence test

The fixed verifier determines a presentation. It supplies the same
test and exact factorial multiplicity to the graph reduction in §7
and the two reductions in Appendix A.
-/

@[expose] public section

namespace GraphCounting.Wilf

open PrimeSearch Turing Turing.MultiTapeTM ComputableInPolyTime

/-- A presentation by the three kinds of incidence statistics. All
input dependence of the test is charged in the stated machine model. -/
structure Presentation (size f : ℕ → ℕ) where
  Label : Type
  [finiteLabels : Fintype Label]
  [orderLabels : LinearOrder Label]
  tier : Label → Fin 4
  Index : Type
  [finiteIndices : Fintype Index]
  what : Index → Statistic tier
  test : ℕ → (Index → ℕ) → Bool
  time : ComputableInPolyTime (Function.uncurry test) (encProd encUnary (encPi encUnary)) encBool
  count : ∀ n, (familyLabels (size n) what (test n)).card = (size n).factorial * f n

theorem Presentation.fromCells {size f : ℕ → ℕ} {table : ℕ → ℕ → ℕ}
    (h : Presentation size f) (oracle : Markers.CellOracle table)
    (hs : ComputableInPolyTime size encUnary encUnary) (hp : ∀ n, 0 < size n) :
    FromTable table encUnary f := by
  let := h.finiteLabels
  let := h.orderLabels
  let := h.finiteIndices
  have raw := familyLabels_from oracle h.what hs hp h.time
  have div := binary_div' (snd encUnary encNat) (binary_factorial.comp (hs.comp (fst _ encNat)))
  have eq (n : ℕ) : (familyLabels (size n) h.what (h.test n)).card / (size n).factorial = f n :=
    by rw [h.count, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  have finished := raw.post (d := fun p => p.2 / (size p.1).factorial) div
  simpa only [eq] using finished

/-- The alphabet and test are fixed over the input lengths of each
verifier. The side can include the time needed to simulate the verifier. -/
def PresentsCounting : Prop :=
  ∀ f ∈ SharpP₁, ∃ size, ComputableInPolyTime size encUnary encUnary ∧
    (∀ n, 0 < size n) ∧ Nonempty (Presentation size f)

theorem table_hard_of_cells {table : ℕ → ℕ → ℕ}
    (oracle : Markers.CellOracle table) (build : PresentsCounting) : TableHard table := by
  intro f hf
  obtain ⟨size, time, pos, ⟨presentation⟩⟩ := build f hf
  exact presentation.fromCells oracle time pos

end GraphCounting.Wilf
