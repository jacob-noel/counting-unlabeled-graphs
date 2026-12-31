import BitTime
import Serialization
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CanonicalPlacement
import GraphIso.Solver.LuksBounded
import GraphIso.TM.Main

/-! # Recover the labeling coset with Lee's closed machine

The input includes the chosen window word. We keep the generator bound
of `luksEntry_spec` through backend substitution so that the cost of
writing the answer can be charged separately.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Solver GraphIso.Sims
open GraphIso.Luks GraphIso.TM

def entry (var : Ty → Type) (x : var Solver.Ty.input) :
    Prog Signature.empty (Ty.inst Ty.unit, Ty.answer Ty.unit) var (Ty.answer Ty.unit) :=
  (solveEntry Ty.unit var x).subst ssImpl

theorem entry_wf {v u : Ty → Type} (x : v Solver.Ty.input) (y : u Solver.Ty.input) :
    Prog.Wf true [⟨Solver.Ty.input,x,y⟩] (entry v x) (entry u y) :=
  (solveEntry_wf (D := Ty.unit) x y).subst ssImpl_wf

variable {n k : ℕ} {w : WinData} {σ : PermData} {gs : GensData}

def work (k n L : ℕ) := 6640 * (n+1)^(9*k^3 + 9*k^2 + 36*k + 8) + 60*L*(n+1)^2

/-- Charge the public entry and retain the size of the returned generating list. -/
theorem solve_short (xy : StrData × StrData)
    (hk : Groups.BoundedSections k (gs.denote n)) (hw : w.Valid n)
    (hσ : σ.Valid n) (good : gs.AllValid n) (inv : IsInvariant (gs.denote n) (w.denote n)) :
    ∃ (ans : AnswerData Ty.unit) (tr : Trace Signature.empty),
      Runs Ctx.empty.O (luksSolver.proc Ty.denote) (entry Ty.denote (xy,w,σ,n,gs)) ans tr ∧
      Trace.localCost tr ≤ work k n gs.length ∧
      AnsOK ssDV n (w.denote n) (σ.denote n) (gs.denote n) (xy.1.denote n) (xy.2.denote n) ans ∧
      ∀ a : CosetData Ty.unit, ans = some a → a.2.gens.length ≤ n*n := by
  let c := 3*k^3 + 3*k^2 + 12*k + 1
  obtain ⟨ans, ⟨_, run, cost, pre⟩, ok, short⟩ :=
    luksEntry_spec (X := ssCtx) (DV := ssDV) (fun op x _ h => ssOracle_meets op x h)
      (fun _ _ _ h => h) (ssLuksBounds n (n^c) _) (primBounded_of_boundedSections hk)
      le_rfl hw hσ good inv (xy := xy)
  obtain ⟨tr, exec, charge⟩ := Runs.subst ssImpl_implements run pre
  refine ⟨ans,tr,exec,?_,ok,short⟩
  rw [Trace.cost_empty] at charge
  have small : Trace.localCost tr ≤ luksSimsCost n gs.length w.1.length c := charge.trans cost
  have bound := luksSimsCost_le_pow (L := gs.length) (c := c) (by unfold c; omega)
    (WinData.length_le hw)
  rw [show 3*c+5 = 9*k^3+9*k^2+36*k+8 by unfold c; ring] at bound
  exact small.trans bound

open Cslib Turing.MultiTapeTM

/-- The promise on the actual data passed to the compiled string solver. -/
def Valid (k : ℕ) (i : Solver.Ty.input.denote) : Prop :=
  let (_,w,σ,n,gs) := i
  Groups.BoundedSections k (GensData.denote n gs) ∧ WinData.Valid n w ∧
    PermData.Valid n σ ∧ GensData.AllValid n gs ∧
    IsInvariant (GensData.denote n gs) (WinData.denote n w)

def Correct (i : Solver.Ty.input.denote) (a : AnswerData Ty.unit) : Prop :=
  let (xy,w,σ,n,gs) := i
  AnsOK ssDV n (WinData.denote n w) (PermData.denote n σ) (GensData.denote n gs)
    (StrData.denote n xy.1) (StrData.denote n xy.2) a ∧
    ∀ d : CosetData Ty.unit, a = some d → d.2.gens.length ≤ n*n

/-- One binary multitape polynomial-time procedure for every fixed
section bound. Correctness holds on every valid serialization. -/
theorem solver_runs_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ i, Valid k i → ∃ a, (Correct i a ∧
        ∃ tr, Runs Ctx.empty.O (luksSolver.proc Ty.denote) (entry Ty.denote i) a tr) ∧
        f (ser Solver.Ty.input i) = ser (Ty.answer Ty.unit) a := by
  have hc : PolynomiallyBounded (fun L => work k L L) := by unfold work; fun_prop
  have hs : PolynomiallyBounded (fun L => 8*(L+1)^4) := by fun_prop
  apply BitTime.program luksSolver entry entry_wf Ctx.empty.O hc hs
  rintro ⟨xy,w,σ,n,gs⟩ ⟨hk,hw,hσ,good,inv⟩
  obtain ⟨a,tr,hr,cost,ok,short⟩ := solve_short xy hk hw hσ good inv
  obtain ⟨hn,hg⟩ := input_bounds (xy := xy) (σd := σ) (gs := gs) hw
  refine ⟨a,tr,⟨⟨ok,short⟩,tr,hr⟩,hr,cost.trans ?_,(answer_bound ok short).trans ?_⟩
  · unfold work
    gcongr
  · gcongr

/-- The answer relation alone suffices for recovering the whole coset. -/
theorem solver_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ i, Valid k i → ∃ a, Correct i a ∧ f (ser Solver.Ty.input i) = ser (Ty.answer Ty.unit) a := by
  obtain ⟨f,poly,run⟩ := solver_runs_poly k
  refine ⟨f,poly,?_⟩
  intro i hi
  obtain ⟨a,⟨ok,_⟩,out⟩ := run i hi
  exact ⟨a,ok,out⟩

/-- Only the two words and the group data are machine inputs. The
selector witnesses the promise about the first word. The same solver
works for all selectors, windows and degrees at this section bound. -/
theorem labeling_coset_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {n : ℕ} {w : WinData} {gs : GensData},
      Groups.BoundedSections k (gs.denote n) → w.Valid n → gs.AllValid n →
      ∀ (inv : IsInvariant (gs.denote n) (w.denote n))
        (F : Canonical (gs.denote n) (w.denote n) ℕ) (c x : StrData),
        Set.EqOn (c.denote n) (F.pick (x.denote n)) (w.denote n) →
        ∃ (t : PermData) (H : GroupData Ty.unit.denote),
          f (ser Solver.Ty.input ((c,x),w,PermData.one n,n,gs)) =
            ser (Ty.answer Ty.unit) (some (t,H)) ∧
          t.Valid n ∧ H.degree = n ∧ H.gens.AllValid n ∧ H.gens.length ≤ n*n ∧
          t.denote n ∈ gs.denote n ∧ Matches (w.denote n) (t.denote n) (c.denote n) (x.denote n) ∧
          H.gens.denote n = aut inv (c.denote n) := by
  obtain ⟨f,poly,run⟩ := solver_poly k
  refine ⟨f,poly,?_⟩
  intro n w gs hk hw good inv F c x chosen
  obtain ⟨ans,⟨ok,small⟩,output⟩ :=
    run ((c,x),w,PermData.one n,n,gs) ⟨hk,hw,PermData.valid_one n,good,inv⟩
  change AnsOK ssDV n (w.denote n) ((PermData.one n).denote n) (gs.denote n)
    (c.denote n) (x.denote n) ans at ok
  rw [PermData.denote_one] at ok
  obtain ⟨s,hs,matchS,shape⟩ := recover F inv chosen ok.isCorrect
  rcases ans with _|⟨t,H⟩
  · simp [AnswerData.denote] at shape
  · obtain ⟨rfl,group⟩ := Prod.mk.inj (Option.some.inj shape)
    exact ⟨t,H,output,ok.1,ok.2.1,ok.2.2.1.1,small _ rfl,hs,matchS,group⟩

end Placement

#print axioms Placement.solver_poly
#print axioms Placement.labeling_coset_poly
