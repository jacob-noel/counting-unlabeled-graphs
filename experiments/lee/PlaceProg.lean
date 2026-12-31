import LayerCosts

/-! # Building the two arrays of the placement permutation

At the new level use the rank in one list to read the corresponding
vertex in the other. Elsewhere the old transporter applies. Reversing
the lists and using the inverse transporter gives the inverse array.
-/

namespace Placement.Stage

open Equiv GraphIso GraphIso.Graph GraphIso.Sims Cost Programs Machine Cslib

section Programs

variable {v : Ty → Type}

private def placeAt (lev : v (.array .nat)) (next : v .nat)
    (xs ys : v (.list .nat)) (f : v (.array .nat)) (u : v .nat) :
    Prog Signature.empty (A,B) v .nat :=
  .bind (.op2 .arrayGet lev u) fun level =>
  .bind (.op2 .natEq level next) fun fresh =>
  .ite fresh
    (.bind (idxOfProg xs u) fun i =>
      .bind (.op0 (.natLit 0)) fun zero =>
      getDProg ys i zero)
    (.op2 .arrayGet f u)

private def placeArray (all : v (.list .nat)) (lev : v (.array .nat))
    (next : v .nat) (xs ys : v (.list .nat)) (f : v (.array .nat)) :
    Prog Signature.empty (A,B) v (.array .nat) :=
  .bind (mapList all (placeAt lev next xs ys f)) fun row => .op1 .arrayOfList row

def placeProg (N : v .nat) (lev : v (.array .nat)) (r : v .nat)
    (t : v Ty.perm) (ys : v (.list .nat)) : Prog Signature.empty (A,B) v Ty.perm :=
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (.op2 .add r one) fun next =>
  .bind (levListProg N lev next) fun xs =>
  .bind (.op1 .range N) fun all =>
  .bind (.op1 .fst t) fun f =>
  .bind (.op1 .snd t) fun g =>
  .bind (placeArray all lev next xs ys f) fun forward =>
  .bind (placeArray all lev next ys xs g) fun inverse =>
  .op2 .pair forward inverse

end Programs

section Scope

variable {U V : Ty → Type} {Γ : WfCtx U V} {rec : Bool}
    {l f : U (.array .nat)} {l' f' : V (.array .nat)}
    {n r : U .nat} {n' r' : V .nat}
    {xs ys all : U (.list .nat)} {xs' ys' all' : V (.list .nat)}

private theorem wf_placeArray (ha : ⟨.list .nat,all,all'⟩ ∈ Γ)
    (hl : ⟨.array .nat,l,l'⟩ ∈ Γ) (hr : ⟨.nat,r,r'⟩ ∈ Γ)
    (hx : ⟨.list .nat,xs,xs'⟩ ∈ Γ) (hy : ⟨.list .nat,ys,ys'⟩ ∈ Γ)
    (hf : ⟨.array .nat,f,f'⟩ ∈ Γ) :
    Prog.Wf rec Γ (placeArray all l r xs ys f) (placeArray all' l' r' xs' ys' f') := by
  unfold placeArray
  refine .bind (wf_mapList ha fun Γ' hΓ u w hu => ?_) fun _ _ =>
    .prim _ (.cons List.mem_cons_self .nil)
  unfold placeAt
  refine .bind (.prim _ (.cons (hΓ hl) (.cons hu .nil))) fun _ _ =>
    .bind (.prim _ (.cons List.mem_cons_self (.cons (by simp [hΓ hr]) .nil))) fun _ _ =>
    .ite List.mem_cons_self ?_ (.prim _ (.cons (by simp [hΓ hf]) (.cons (by simp [hu]) .nil)))
  exact .bind (wf_idxOfProg (by simp [hΓ hx]) (by simp [hu])) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    wf_getDProg (by simp [hΓ hy]) (by simp) List.mem_cons_self

theorem wf_placeProg {t : U Ty.perm} {t' : V Ty.perm} (hn : ⟨.nat,n,n'⟩ ∈ Γ)
    (hl : ⟨.array .nat,l,l'⟩ ∈ Γ) (hr : ⟨.nat,r,r'⟩ ∈ Γ)
    (ht : ⟨Ty.perm,t,t'⟩ ∈ Γ) (hy : ⟨.list .nat,ys,ys'⟩ ∈ Γ) :
    Prog.Wf rec Γ (placeProg n l r t ys) (placeProg n' l' r' t' ys') := by
  unfold placeProg
  refine .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_levListProg (by simp [hn]) (by simp [hl]) List.mem_cons_self) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_placeArray (by simp) (by simp [hl]) (by simp) (by simp) (by simp [hy])
      (by simp)) fun _ _ =>
    .bind (wf_placeArray (by simp) (by simp [hl]) (by simp) (by simp [hy]) (by simp)
      (by simp)) fun _ _ =>
    .prim _ (by prog_wf)

end Scope

variable {s : Stage} {G : GraphData} {gs : GensData} {roots : List ℕ}

/-- Both lists have length at most N, so even a full scan of each
one for every vertex has quadratic cost. -/
def placeCost (N : ℕ) := 2 * (N * (20*N+17) + N + 3) + 8*N + 9

theorem placeCost_poly : PolynomiallyBounded placeCost := by
  unfold placeCost
  fun_prop

private theorem run_placeAt {xs ys : List ℕ} {f : Array ℕ} {t : Perm (Fin s.N)}
    (hx : xs.length ≤ s.N) (hy : ys.length ≤ s.N)
    (read : ∀ u < s.N, get f u = act t u) (u : ℕ) (hu : u < s.N) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (placeAt s.lev (s.r+1) xs ys f u) (s.place t xs ys u) (20*s.N+14) := by
  unfold placeAt
  by_cases h : get s.lev u = s.r+1
  · apply RunsWithin.mono
    case h =>
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_with RunsWithin.ite_pos (show (get s.lev u == s.r+1) = true by simp [h]) _
      run_step (Graph.RunsWithin.idxOfProg xs u)
      run_step (RunsWithin.prim _ _)
      exact (Graph.RunsWithin.getDProg ys _ 0).of_eq (by simp [place,h])
    case hc =>
      simp only [Prim.cost]
      omega
  · apply RunsWithin.mono
    case h =>
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      run_with RunsWithin.ite_neg (show (get s.lev u == s.r+1) = false by simpa using h) _
      exact RunsWithin.prim_le (show get f u = _ by simp [place,h,read u hu]) le_rfl
    case hc =>
      simp only [Prim.cost]
      omega

private theorem run_placeArray {xs ys : List ℕ} {f : Array ℕ} {t : Perm (Fin s.N)}
    (hx : xs.length ≤ s.N) (hy : ys.length ≤ s.N)
    (read : ∀ u < s.N, get f u = act t u) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (placeArray (List.range s.N) s.lev (s.r+1) xs ys f)
      ((List.range s.N).map (s.place t xs ys)).toArray (s.N * (20*s.N+17) + s.N + 3) := by
  unfold placeArray
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.mapList_le (F := s.place t xs ys) fun u hu =>
      run_placeAt hx hy read u (List.mem_range.mp hu))
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,List.length_map,List.length_range,
      show 20*s.N + 14 + 3 = 20*s.N + 17 by omega]
    omega

theorem run_placeProg (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (placeProg s.N s.lev s.r (s.transporter gs G) (s.newOrder gs G))
      (s.placement gs G) (placeCost s.N) := by
  have valid := (transporter_spec eq G).1
  have hx : s.nextPoints.length ≤ s.N := length_levList_le _ _ _
  have hy := (newOrder_perm hg eq).length_eq.le.trans hx
  have f (u : ℕ) (hu : u < s.N) : get (s.transporter gs G).1 u = act (s.old gs G) u := by
    rw [act_of_lt _ hu]
    exact (PermData.val_denote_apply valid ⟨u,hu⟩).symm
  have g (u : ℕ) (hu : u < s.N) : get (s.transporter gs G).2 u = act (s.old gs G)⁻¹ u := by
    rw [act_of_lt _ hu]
    exact (PermData.val_denote_inv_apply valid ⟨u,hu⟩).symm
  unfold placeProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Graph.RunsWithin.levListProg s.N s.lev (s.r+1))
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run_placeArray hx hy f)
    run_step (run_placeArray hy hx g)
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [placeCost,Prim.cost,Args.head_cons]
    omega

end Placement.Stage
