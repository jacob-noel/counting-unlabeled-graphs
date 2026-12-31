import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import GraphIso.TM.Main

/-! # Polynomial bit time for serialized programs

Lee's compiler charges the trace cost and the lengths of both words.
A polynomial bound in the input length on these three quantities gives
a total binary multitape computation agreeing with every promised run.
-/

namespace Placement.BitTime

open Cslib Turing Turing.MultiTapeTM ComputableInPolyTime
open Polynomial (C X)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- With the compiler's constant κ fixed, this is `mainPoly + 1`. -/
def clock (κ cost input output : ℕ) : ℕ :=
  (κ * (cost + input + output + 1)) ^ 120 + 1

noncomputable def budget (κ : ℕ) (p q : Polynomial ℕ) : Polynomial ℕ :=
  (C κ * (p + X + q + 1)) ^ 120 + 1

theorem clock_le {cost input output : ℕ} {p q : Polynomial ℕ} (κ : ℕ)
    (hc : cost ≤ p.eval input) (ho : output ≤ q.eval input) :
    clock κ cost input output ≤ (budget κ p q).eval input := by
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.mul_le_mul_left κ
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hc input) ho) 1)) 120) 1

variable (tm : FinTM2)

abbrev Input := List (tm.Γ tm.k₀)
abbrev Output := List (tm.Γ tm.k₁)

/-- Read the output stack after a fixed polynomial number of steps.
Halting configurations stay fixed for the rest of the computation. -/
def run (p : Polynomial ℕ) (x : Input tm) : Output tm :=
  ((TM2.stepTotal tm.m)^[p.eval x.length] (initList tm x)).stk tm.k₁

theorem run_eq {p q : Polynomial ℕ} {x : Input tm} {y : Output tm} {κ cost : ℕ}
    (hc : cost ≤ p.eval x.length) (ho : y.length ≤ q.eval x.length)
    (h : TM2OutputsInTime tm x (some y) (clock κ cost x.length y.length)) :
    run tm (budget κ p q) x = y := by
  have padded : TM2OutputsInTime tm x (some y) ((budget κ p q).eval x.length) :=
    { toEvalsTo := h.toEvalsTo, steps_le_m := h.steps_le_m.trans (clock_le κ hc ho) }
  rw [run, TM2.iterate_stepTotal_of_evals tm x y _ padded]
  simp [haltList]

variable [∀ k, Finite (tm.Γ k)]

theorem run_poly (p : Polynomial ℕ) :
    ComputableInPolyTime (run tm p)
      (encList (encFinite (tm.Γ tm.k₀))) (encList (encFinite (tm.Γ tm.k₁))) :=
  (dpi_apply _ tm.k₁).comp (TM2.cfg_stacks.comp (TM2.run_polyTime tm p))

private theorem majorant {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n := by
  obtain ⟨c,d,h⟩ := polynomiallyBounded_iff_le.mp h
  exact ⟨C c * (X + 1)^d, fun n => by simpa using h n⟩

/-- The same total function works for every run inside the bounds. -/
theorem serialized (κ : ℕ) {cost size : ℕ → ℕ}
    (hc : PolynomiallyBounded cost) (hs : PolynomiallyBounded size) :
    ∃ f : Input tm → Output tm, ComputableInPolyTime f
      (encList (encFinite (tm.Γ tm.k₀))) (encList (encFinite (tm.Γ tm.k₁))) ∧
      ∀ x y c, c ≤ cost x.length → y.length ≤ size x.length →
        TM2OutputsInTime tm x (some y) (clock κ c x.length y.length) → f x = y := by
  obtain ⟨p,hp⟩ := majorant hc
  obtain ⟨q,hq⟩ := majorant hs
  refine ⟨run tm (budget κ p q), run_poly tm _, ?_⟩
  intro x y c le short h
  exact run_eq tm (le.trans (hp _)) (short.trans (hq _)) h

open GraphIso.Cost GraphIso.TM

/-- All the working stacks have finite alphabets, including the return stack. -/
private theorem finite_stacks (prog : Program Stk Sym Rg Bool) :
    ∀ k, Finite ((toFinTM2 prog .inp .out).Γ k) := by
  change ∀ k : Option Stk, Finite (MΓ prog k)
  rintro (_ | k) <;> simp only [MΓ] <;> infer_instance

/-- The promise and the answer relation need only hold on source inputs.
The bit machine need not decide the promise or compute the trace cost. -/
theorem program {a b i o : Ty} (Pr : WfProc Signature.empty a b)
    (E : (var : Ty → Type) → var i → Prog Signature.empty (a, b) var o)
    (wf : ∀ x₁ x₂, Prog.Wf true [⟨i, x₁, x₂⟩] (E Ty.denote x₁) (E Lv x₂))
    (O : Oracle Signature.empty)
    {cost size : ℕ → ℕ} (hc : PolynomiallyBounded cost) (hs : PolynomiallyBounded size)
    (valid : i.denote → Prop) (answer : i.denote → o.denote → Prop)
    (runs : ∀ x, valid x → ∃ y tr, answer x y ∧
      Runs O (Pr.proc Ty.denote) (E Ty.denote x) y tr ∧
      Trace.localCost tr ≤ cost (ser i x).length ∧
      (ser o y).length ≤ size (ser i x).length) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ x, valid x → ∃ y, answer x y ∧ f (ser i x) = ser o y := by
  let κ := kappa (wt i) (wt o) (kP Pr E) (dP Pr E) (psize 1 (E Lv 0))
  let := finite_stacks (mainProg Pr E)
  obtain ⟨f,poly,eq⟩ := serialized (toFinTM2 (mainProg Pr E) .inp .out) κ hc hs
  refine ⟨f,poly,?_⟩
  intro x hx
  obtain ⟨y,tr,ok,hr,hc',hs'⟩ := runs x hx
  exact ⟨y,ok,eq (ser i x) (ser o y) _ hc' hs' (main_tm Pr E wf O hr)⟩

#print axioms Placement.BitTime.program

end Placement.BitTime
