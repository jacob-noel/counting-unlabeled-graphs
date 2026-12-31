import SelectProg
import LabelEntry
import LabelBound

/-! # Polynomial bit time for canonical placement and its labeling coset

The public request contains just one word, duplicated in the two
string slots. The entry computes the selected word and feeds it to
the solver before returning either output.
-/

namespace Placement.Machine

open GraphIso Cost Sims Luks TM Cslib

abbrev Output := Ty.prod Ty.str (Ty.answer Ty.unit)

def procedure : WfProc Signature.empty A B :=
  WfProc.subst ⟨combined,combined_wf⟩ ⟨ssImpl,ssImpl_wf⟩

def start (v : Ty → Type) (x : v Solver.Ty.input) :
    Prog Signature.empty (A,B) v Output :=
  (labelEntry v x).subst ssImpl

theorem start_wf {U V : Ty → Type} (x : U Solver.Ty.input) (y : V Solver.Ty.input) :
    Prog.Wf true [⟨Solver.Ty.input,x,y⟩] (start U x) (start V y) :=
  (labelEntry_wf x y).subst ssImpl_wf

abbrev exponent (k : ℕ) := 3*k^3 + 3*k^2 + 12*k + 1

variable {k n : ℕ} {gs : GensData} {pts : List ℕ} {x : StrData}

/-- Trace cost before changing the size variable from the degree
to the length of the input. -/
def visitCost (k n : ℕ) :=
  unitCost n (exponent k) * (12 * (n+1)^(exponent k+1))

theorem visitCost_poly (k : ℕ) : PolynomiallyBounded (visitCost k) := by
  have := unitCost_poly (exponent k)
  unfold visitCost
  fun_prop

theorem run_label_le {L : ℕ} (i : Input n gs pts) (hk : Groups.BoundedSections k (gs.denote n))
    (x : StrData) (hn : n ≤ L) (hgs : gs.length ≤ L) :
    let input := request n gs (WinData.ofPoints n pts) x x
    ∃ tr, Runs Ctx.empty.O (procedure.proc Ty.denote) (start Ty.denote input)
        (labelData n gs pts x) tr ∧
      Trace.localCost tr ≤ visitCost k n + labelCost L (exponent k) := by
  have he : 1 ≤ exponent k := Nat.le_add_left 1 _
  have prim := primBounded_of_boundedSections hk
  obtain ⟨_,eq,short⟩ := generateModel_spec i.good
  have len : (ordered pts).length ≤ pts.length := (List.length_insertionSort _ _).le
  have child := run_combined n pts.length he i.prepare short (by rwa [eq]) len x
  obtain ⟨_,run,cost,pre⟩ := run_labelEntry i hn hgs combined_solver prim he child
  obtain ⟨tr,closed,charge⟩ := Runs.subst ssImpl_implements run pre
  rw [Trace.cost_empty] at charge
  refine ⟨tr,closed,(charge.trans cost).trans (Nat.add_le_add_right ?_ _)⟩
  have calls := (select_calls i hk x).trans luksBound_le
  have len' : pts.length ≤ n := WinData.length_le i.valid
  apply Nat.mul_le_mul_left
  exact calls.trans (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (Nat.succ_le_succ len') _))


def Promised (k : ℕ) (a : Solver.Ty.input.denote) : Prop :=
  ∃ (n : ℕ) (gs : GensData) (pts : List ℕ) (x : StrData), Input n gs pts ∧
    Groups.BoundedSections k (gs.denote n) ∧ x.size = n ∧
    a = request n gs (WinData.ofPoints n pts) x x

def answer (a : Solver.Ty.input.denote) : Output.denote :=
  let ((x,_),w,_,n,gs) := a
  labelData n gs w.1 x

end Placement.Machine

namespace Placement

open GraphIso Cost TM Machine Cslib Turing.MultiTapeTM

/-- For a fixed section bound, one polynomial-time multitape machine
computes both the word and the full labeling coset from the original
word, generators and window. -/
theorem label_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {n : ℕ} {gs : GensData} {pts : List ℕ} {x : StrData},
        Input n gs pts → Groups.BoundedSections k (gs.denote n) → x.size = n →
        f (ser Solver.Ty.input (request n gs (WinData.ofPoints n pts) x x)) =
          ser Machine.Output (labelData n gs pts x) := by
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp (visitCost_poly k)
  have hc : PolynomiallyBounded (fun L => c*(L+1)^d + labelCost L (exponent k)) := by
    have := labelCost_poly (exponent k)
    fun_prop
  have hs : PolynomiallyBounded (fun L => L + 8*(L+1)^4) := by fun_prop
  suffices ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ a, Promised k a → ∃ y, y = answer a ∧
        f (ser Solver.Ty.input a) = ser Machine.Output y by
    obtain ⟨f,poly,correct⟩ := this
    refine ⟨f,poly,?_⟩
    intro n gs pts x i hk hx
    obtain ⟨_,rfl,eq⟩ := correct _ ⟨n,gs,pts,x,i,hk,hx,rfl⟩
    exact eq
  apply BitTime.program procedure start start_wf Ctx.empty.O hc hs
  rintro _ ⟨n,gs,pts,x,i,hk,hx,rfl⟩
  obtain ⟨hn,hgs⟩ := input_bounds (xy := (x,x)) (σd := PermData.one n) (gs := gs) i.valid
  obtain ⟨tr,exec,cost⟩ := run_label_le i hk x hn hgs
  refine ⟨_,tr,rfl,exec,cost.trans (Nat.add_le_add_right ((bound n).trans ?_) _),
    label_bound i hx⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)

end Placement

#print axioms Placement.label_poly
