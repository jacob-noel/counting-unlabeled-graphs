import CosetMachine

/-! # Recovering a transporter for a selected window word

A run of the closed solver determines a unique represented answer,
including the order of its generators. We expose this answer as a Lean
function. The compiled computation uses the polynomial clock of the
solver on the promised inputs.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Solver GraphIso.Sims GraphIso.TM

private def ready (n : ℕ) (gs : GensData) (w : WinData) : Bool :=
  w.validB n && gs.allValidB n && gs.invariantB w

variable {n : ℕ} {gs : GensData} {w : WinData} {pts : List ℕ} {c x : StrData}

private theorem ready_iff :
    ready n gs w = true ↔
      w.Valid n ∧ gs.AllValid n ∧ IsInvariant (gs.denote n) (w.denote n) := by
  rw [ready, Bool.and_eq_true, Bool.and_eq_true, WinData.validB_iff, GensData.allValidB_iff]
  constructor
  · rintro ⟨⟨hw,hg⟩,hi⟩
    exact ⟨hw,hg,(GensData.invariantB_iff hg hw).mp hi⟩
  · rintro ⟨hw,hg,hi⟩
    exact ⟨⟨hw,hg⟩,(GensData.invariantB_iff hg hw).mpr hi⟩

def request (n : ℕ) (gs : GensData) (w : WinData) (c x : StrData) : Solver.Ty.input.denote :=
  ((c,x),w,PermData.one n,n,gs)

/-- Double the interpreter depth at each retry. Once a run succeeds,
larger depths give the same answer and trace. -/
private def attempt (i : Solver.Ty.input.denote) (round : ℕ) :=
  Cost.eval Ctx.empty.O (luksSolver.proc Ty.denote) (2^round) (entry Ty.denote i)

private theorem terminates (h : ready n gs w = true) (c x : StrData) :
    ∃ round, (attempt (request n gs w c x) round).isSome = true := by
  obtain ⟨hw,hg,inv⟩ := ready_iff.mp h
  obtain ⟨a,tr,⟨fuel,run⟩,_,_⟩ :=
    solve_luks_any (xy := (c,x)) hw (PermData.valid_one n) hg inv
  exact ⟨fuel, Option.isSome_iff_exists.mpr ⟨(a,tr),eval_mono fuel.lt_two_pow_self.le run⟩⟩

/-- Evaluate the same solver on every valid input. The default on a
malformed group or window is the empty answer. -/
def solve (n : ℕ) (gs : GensData) (w : WinData) (c x : StrData) : AnswerData Ty.unit :=
  if h : ready n gs w then
    let ok := terminates h c x
    ((attempt (request n gs w c x) (Nat.find ok)).get (Nat.find_spec ok)).1
  else none

private theorem solve_run (h : ready n gs w = true) (c x : StrData) :
    ∃ tr, Runs Ctx.empty.O (luksSolver.proc Ty.denote)
      (entry Ty.denote (request n gs w c x)) (solve n gs w c x) tr := by
  rw [solve, dite_eq_left h]
  let ok := terminates h c x
  let r := attempt (request n gs w c x) (Nat.find ok)
  exact ⟨(r.get (Nat.find_spec ok)).2,2^(Nat.find ok),(Option.some_get (Nat.find_spec ok)).symm⟩

/-- On every valid request the pure answer is the result of a run
of the closed program. This identifies the answer even when the program
is used inside another recursive procedure. -/
theorem solve_runs (c x : StrData) (hw : w.Valid n) (good : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (w.denote n)) :
    ∃ tr, Runs Ctx.empty.O (luksSolver.proc Ty.denote)
      (entry Ty.denote (request n gs w c x)) (solve n gs w c x) tr :=
  solve_run (ready_iff.mpr ⟨hw,good,inv⟩) c x

/-- The input word on the left specifies the desired placement.
The right word is the one being transported. -/
def transport (n : ℕ) (gs : GensData) (pts : List ℕ) (c x : StrData) :
    PermData × GensData :=
  match solve n gs (WinData.ofPoints n pts) c x with
  | some (t,H) => (t,H.gens)
  | none => (PermData.one n,[])

/-- Even without a fixed section bound, the returned generating list is
short. For this use the order of the group itself bounds its sections. -/
private theorem solve_spec (hw : w.Valid n) (good : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (w.denote n)) :
    AnsOK ssDV n (w.denote n) 1 (gs.denote n) (c.denote n) (x.denote n)
        (solve n gs w c x) ∧
      ∀ d : CosetData Ty.unit, solve n gs w c x = some d → d.2.gens.length ≤ n*n := by
  obtain ⟨_,run⟩ := solve_runs c x hw good inv
  obtain ⟨a,tr,hr,_,ok,small⟩ := solve_short (c,x) Groups.boundedSections_card
    hw (PermData.valid_one n) good inv
  rw [(run.unique hr).1]
  rw [PermData.denote_one] at ok
  exact ⟨ok,small⟩

/-- The selected placement is attainable, so the solver returns the
actual transporter and generators rather than the default. -/
theorem transport_answer (hw : (WinData.ofPoints n pts).Valid n) (good : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (ptsSet n pts))
    (hit : ∃ s ∈ gs.denote n, Matches (ptsSet n pts) s (c.denote n) (x.denote n)) :
    let (t,H) := transport n gs pts c x
    solve n gs (WinData.ofPoints n pts) c x = some (t,n,H,()) := by
  have ok := (solve_spec (c := c) (x := x) hw good inv).1
  unfold transport
  cases eq : solve n gs (WinData.ofPoints n pts) c x with
  | none =>
    obtain ⟨s,hs,hm⟩ := hit
    have mem : s ∈ iso (ptsSet n pts) 1 (gs.denote n) (c.denote n) (x.denote n) :=
      mem_iso.mpr ⟨by simpa using hs,hm⟩
    rw [eq] at ok
    exact (Set.notMem_empty s (ok ▸ mem)).elim
  | some a =>
    obtain ⟨t,d,H,u⟩ := a
    rw [eq] at ok
    have degree : d = n := ok.2.1
    subst d
    rfl

theorem transport_spec (hw : (WinData.ofPoints n pts).Valid n) (good : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (ptsSet n pts))
    (hit : ∃ s ∈ gs.denote n, Matches (ptsSet n pts) s (c.denote n) (x.denote n)) :
    let (t,H) := transport n gs pts c x
    t.Valid n ∧ t.denote n ∈ gs.denote n ∧
      Matches (ptsSet n pts) (t.denote n) (c.denote n) (x.denote n) ∧
      H.AllValid n ∧ H.denote n = aut inv (c.denote n) ∧ H.length ≤ n*n := by
  obtain ⟨ok,small⟩ := solve_spec (c := c) (x := x) hw good inv
  have result := transport_answer hw good inv hit
  obtain ⟨t,H,eq⟩ : ∃ t H, solve n gs (WinData.ofPoints n pts) c x = some (t,n,H,()) :=
    ⟨_,_,result⟩
  unfold transport
  rw [eq] at ok ⊢
  have rep := (Answer.IsCorrect.of_some inv ok.isCorrect).1
  obtain ⟨mem,hm⟩ := mem_iso.mp rep
  exact ⟨ok.1, by simpa using mem, hm, ok.2.2.1.1, ok.eq_aut inv, small _ eq⟩

open Cslib Turing.MultiTapeTM

/-- On successful inputs the polynomial-time machine agrees with the
pure function, including its choice and order of the generators. -/
theorem transport_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {n : ℕ} {gs : GensData} {pts : List ℕ} {c x : StrData},
        Groups.BoundedSections k (gs.denote n) →
        (WinData.ofPoints n pts).Valid n → gs.AllValid n →
        IsInvariant (gs.denote n) (ptsSet n pts) →
        (∃ s ∈ gs.denote n, Matches (ptsSet n pts) s (c.denote n) (x.denote n)) →
        let (t,H) := transport n gs pts c x
        f (ser Solver.Ty.input (request n gs (WinData.ofPoints n pts) c x)) =
          ser (Ty.answer Ty.unit) (some (t,n,H,())) := by
  obtain ⟨f,poly,run⟩ := solver_runs_poly k
  refine ⟨f,poly,?_⟩
  intro n gs pts c x hk hw good inv hit
  obtain ⟨a,⟨_,_,hr⟩,out⟩ :=
    run (request n gs (WinData.ofPoints n pts) c x) ⟨hk,hw,PermData.valid_one n,good,inv⟩
  obtain ⟨_,hs⟩ := solve_runs c x hw good inv
  exact out.trans (congrArg (ser (Ty.answer Ty.unit))
    ((hr.unique hs).1.trans (transport_answer hw good inv hit)))

end Placement

#print axioms Placement.transport_spec
#print axioms Placement.transport_poly
