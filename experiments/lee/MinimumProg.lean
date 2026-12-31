import Selection
import GraphIso.Coherent.ListProg

/-! # Choosing the first minimizing branch

Perform a single left-to-right pass. Compare only the current window
but keep the whole winning word. Replacing the incumbent only on a
strict improvement preserves the off-window entries even in a tie.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Coherent GraphIso.Sims

variable {S : Signature} {rec : Ty × Ty}

section Programs

variable {var : Ty → Type}

private def keyProg (pts : var (.list .nat)) (x : var Ty.str) : Prog S rec var (.list .nat) :=
  mapList pts fun i => .op2 .arrayGet x i

private def betterProg (pts : var (.list .nat)) (inc next : var Ty.str) : Prog S rec var Ty.str :=
  .bind (keyProg pts inc) fun a =>
  .bind (keyProg pts next) fun b =>
  .bind (cmpNProg a b) fun order =>
  .bind (.op0 (.natLit 2)) fun greater =>
  .bind (.op2 .natEq order greater) fun improve =>
  .ite improve (.ret next) (.ret inc)

def minimumProg (pts : var (.list .nat)) (words : var (.list Ty.str)) : Prog S rec var Ty.str :=
  .caseList words
    (.bind (.op0 .nil) fun empty => .op1 .arrayOfList empty)
    fun first rest => .foldList rest first (betterProg pts)

end Programs

section Wf

variable {v w : Ty → Type} {r : Bool} {Γ : WfCtx v w}

private theorem wf_keyProg {p : v (.list .nat)} {q : w (.list .nat)} {x : v Ty.str} {y : w Ty.str}
    (hp : ⟨.list .nat,p,q⟩ ∈ Γ) (hx : ⟨Ty.str,x,y⟩ ∈ Γ) :
    Prog.Wf (S := S) (rec := rec) r Γ (keyProg p x) (keyProg q y) := by
  unfold keyProg
  apply wf_mapList hp
  intro Δ inc _ _ hi
  exact .prim _ (.cons (inc hx) (.cons hi .nil))

private theorem wf_betterProg {p : v (.list .nat)} {q : w (.list .nat)}
    {a x : v Ty.str} {b y : w Ty.str}
    (hp : ⟨.list .nat,p,q⟩ ∈ Γ) (ha : ⟨Ty.str,a,b⟩ ∈ Γ) (hx : ⟨Ty.str,x,y⟩ ∈ Γ) :
    Prog.Wf (S := S) (rec := rec) r Γ (betterProg p a x) (betterProg q b y) := by
  unfold betterProg
  refine .bind (wf_keyProg hp ha) fun _ _ =>
    .bind (wf_keyProg (by simp [hp]) (by simp [hx])) fun _ _ =>
      .bind (wfCmp_cmpN _ (List.Subset.refl _) _ _ _ _ (by simp) (by simp)) fun _ _ => ?_
  prog_wf

theorem wf_minimumProg {p : v (.list .nat)} {q : w (.list .nat)}
    {xs : v (.list Ty.str)} {ys : w (.list Ty.str)}
    (hp : ⟨.list .nat,p,q⟩ ∈ Γ) (hxs : ⟨.list Ty.str,xs,ys⟩ ∈ Γ) :
    Prog.Wf (S := S) (rec := rec) r Γ (minimumProg p xs) (minimumProg q ys) := by
  unfold minimumProg
  refine .caseList hxs ?_ fun _ _ _ _ => .foldList (by simp) (by simp) fun _ _ _ _ => ?_
  · prog_wf
  · exact wf_betterProg (by simp [hp]) (by simp) (by simp)

end Wf

section Execution

variable {a b : Ty} {X : Ctx S} {body : a.denote → Prog S (a, b) Ty.denote b}

private theorem keyProg_spec (pts : List ℕ) (x : StrData) :
    RunsWithin X body (keyProg pts x) (key pts x) (pts.length * (1 + 3) + 2) := by
  unfold keyProg key
  exact RunsWithin.mapList_le fun _ _ => RunsWithin.prim_le rfl le_rfl

private theorem betterProg_spec (pts : List ℕ) (x y : StrData) :
    RunsWithin X body (betterProg pts x y)
      (if key pts y < key pts x then y else x) (22*pts.length + 15) := by
  unfold betterProg
  have cmp := RunsWithin.cmpNProg (X := X) (body := body) (key pts x) (key pts y)
  rw [show (key pts x).length = pts.length by simp [key]] at cmp
  apply RunsWithin.mono
  case h =>
    run_step (keyProg_spec pts x)
    run_step (keyProg_spec pts y)
    run_step cmp
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    split
    next h =>
      exact RunsWithin.ite_pos (show decide (ord3 (key pts x) (key pts y) = 2) = true by
        simp [ord3_eq_two,h]) (RunsWithin.ret _)
    next h =>
      exact RunsWithin.ite_neg (show decide (ord3 (key pts x) (key pts y) = 2) = false by
        simp [ord3_eq_two,h]) (RunsWithin.ret _)
  case hc => simp only [Prim.cost]; omega

private def winner (pts : List ℕ) (a b : Result) : Result :=
  if key pts b.word < key pts a.word then b else a

private theorem first_two (pts : List ℕ) (a b : Result) (rs : List Result) :
    chooseWord pts (a :: b :: rs) = chooseWord pts (winner pts a b :: rs) := by
  simp only [chooseWord,List.argmin,List.foldl_cons,List.argAux,winner]
  split <;> rfl

private theorem scan_spec (pts : List ℕ) (first : Result) (rs : List Result) :
    RunsWithin X body
      (.foldList (rs.map Result.word) first.word (betterProg pts))
      (chooseWord pts (first :: rs)) (rs.length*(22*pts.length+16)) := by
  induction rs generalizing first with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact RunsWithin.foldList_nil
  | cons r rs ih =>
    have step : RunsWithin X body (betterProg pts first.word r.word)
        (winner pts first r).word (22*pts.length+15) := by
      simpa only [winner,apply_ite Result.word] using
        betterProg_spec (X := X) (body := body) pts first.word r.word
    rw [first_two, List.map_cons]
    refine (RunsWithin.foldList_cons step (ih (winner pts first r))).mono ?_
    rw [List.length_cons,Nat.succ_mul rs.length]
    omega

/-- A full-word minimum in one pass, with the tie convention of
`List.argmin` on the original result list and an empty default. -/
theorem minimumProg_spec (pts : List ℕ) (rs : List Result) :
    RunsWithin X body (minimumProg pts (rs.map Result.word)) (chooseWord pts rs)
      (rs.length*(100*pts.length+100)+100) := by
  cases rs with
  | nil =>
    refine (RunsWithin.caseList_nil (k := 2) ?_).mono (by simp)
    exact RunsWithin.bind_le (RunsWithin.prim _ _) (RunsWithin.prim_le rfl le_rfl) le_rfl
  | cons first rs =>
    refine (RunsWithin.caseList_cons (scan_spec pts first rs)).mono ?_
    rw [List.length_cons,Nat.succ_mul rs.length]
    have := Nat.mul_le_mul_left rs.length (show 22*pts.length+16 ≤ 100*pts.length+100 by omega)
    omega

end Execution

end Placement

#print axioms Placement.wf_minimumProg
#print axioms Placement.minimumProg_spec
