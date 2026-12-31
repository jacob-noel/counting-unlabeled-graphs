module

public import GraphCounting.Wilf.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-! # The W1 clock

Here the clock is directly a function of the vertex count. There is no
separate space condition. The number of work-tape squares visited by
time t is at most k(t+1) on a k-tape machine.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Cslib Turing Turing.MultiTapeTM

/-- A single deterministic machine, reading n ones and writing the bits
of the answer within polynomial time. -/
def W1 (f : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q)
    (t : ℕ → ℕ), PolynomiallyBounded t ∧ ∀ n,
      let c := tm.runFrom (tm.initCfg (List.replicate n true)) (t n)
      c.state = none ∧ c.output = (f n).bits

theorem W1_iff {f : ℕ → ℕ} : W1 f ↔ f ∈ FP₁ := by
  rw [mem_FP₁_iff_machine]
  constructor
  · rintro ⟨k,Q,hQ,tm,t,ht,h⟩
    refine ⟨t, fun n => k * (t n + 1), ht,
      (PolynomiallyBounded.const k).mul (ht.add (PolynomiallyBounded.const 1)),
      k,Q,hQ,tm,fun n => ?_⟩
    simp only [encUnary_apply, encNat_apply, List.length_replicate,
      computesInTimeAndSpace_iff_exists_runPath]
    let path := MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg (List.replicate n true)) (t n)
    exact ⟨path, rfl, (h n).1, (h n).2, le_rfl, path.space_le_mul_time_add_one⟩
  · rintro ⟨t,_,ht,_,k,Q,hQ,tm,run⟩
    refine ⟨k,Q,hQ,tm,t,ht,fun n => ?_⟩
    have r := run n
    simp only [encUnary_apply, encNat_apply, List.length_replicate] at r
    exact r.runFrom_of_le le_rfl

end GraphCounting.Wilf
