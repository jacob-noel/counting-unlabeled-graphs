import LayerCosts

/-! # Listing the next vertices in canonical order

Enumerate the parent sets in the order used by the attachment word.
The transporter's forward array sends a parent set back to the input
labels, where a class scan gives its vertices. Traversing the sets in
reverse lets the fold prepend each class in its original order.
-/

namespace Placement.Stage

open GraphIso GraphIso.Graph Cost Programs
open GraphIso.Graph.Valence (subsR nsub subAt)

variable {v : Ty → Type}

private def prependProg (G : v Ty.graph) (lev : v (.array .nat)) (r : v .nat)
    (fresh : v (.list .nat)) (f : v (.array .nat)) (acc T : v (.list .nat)) :
    Prog Signature.empty (Machine.A,Machine.B) v (.list .nat) :=
  .bind (mapGetProg f T) fun parents =>
  .bind (classProg G lev r fresh parents) fun block =>
  .op2 .append block acc

def newOrderProg (Δ : ℕ) (N : v .nat) (G : v Ty.graph) (lev : v (.array .nat))
    (r : v .nat) (t : v Ty.perm) :
    Prog Signature.empty (Machine.A,Machine.B) v (.list .nat) :=
  .bind (levListProg N lev r) fun old =>
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (.op2 .add r one) fun next =>
  .bind (levListProg N lev next) fun fresh =>
  .bind (Valence.subsProg Δ old) fun sets =>
  .bind (.op1 .fst t) fun f =>
  .bind (.op1 .reverse sets) fun rev =>
  .bind (.op0 .nil) fun nil =>
  .foldList rev nil (prependProg G lev r fresh f)

theorem wf_newOrderProg (Δ : ℕ) {b : Bool} {U V : Ty → Type} {Γ : WfCtx U V}
    {n₁ r₁ : U .nat} {n₂ r₂ : V .nat} {g₁ : U Ty.graph} {g₂ : V Ty.graph}
    {l₁ : U (.array .nat)} {l₂ : V (.array .nat)} {t₁ : U Ty.perm} {t₂ : V Ty.perm}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hG : ⟨Ty.graph,g₁,g₂⟩ ∈ Γ) (hl : ⟨.array .nat,l₁,l₂⟩ ∈ Γ)
    (hr : ⟨.nat,r₁,r₂⟩ ∈ Γ) (ht : ⟨Ty.perm,t₁,t₂⟩ ∈ Γ) :
    Prog.Wf b Γ (newOrderProg Δ n₁ g₁ l₁ r₁ t₁) (newOrderProg Δ n₂ g₂ l₂ r₂ t₂) := by
  unfold newOrderProg
  refine .bind (wf_levListProg hn hl hr) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hr]) (.cons (List.Mem.head _) .nil))) fun _ _ =>
    .bind (wf_levListProg (by simp [hn]) (by simp [hl]) (List.Mem.head _)) fun _ _ =>
    .bind (Valence.wf_subsProg Δ (by simp)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [ht]) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .foldList (by simp) (List.Mem.head _) fun _ _ _ _ => ?_
  unfold prependProg
  refine .bind (by unfold mapGetProg mapList; prog_wf) fun _ _ =>
    .bind (wf_classProg (by simp [hG]) (by simp [hl]) (by simp [hr]) (by simp)
      (List.Mem.head _)) fun _ _ => ?_
  prog_wf

variable {s : Stage} {gs : GensData} {G : GraphData} {roots : List ℕ}

private def readBlock (s : Stage) (G : GraphData) (t : PermData) (T : List ℕ) :=
  classB G s.lev s.r s.nextPoints (mapGet t.1 T)

/-- Scanning the list of subsets directly agrees with visiting their
indices. The class scan tests equality of sets, so no sort is needed
after applying the transporter. -/
private theorem read_blocks (eq : gs.denote s.N = s.group G) :
    (subsR s.Δ s.points).flatMap (readBlock s G (s.transporter gs G)) = s.newOrder gs G := by
  have enumerate : (List.range (nsub s.Δ s.points)).map (subAt s.Δ s.points) =
      subsR s.Δ s.points := by
    refine List.ext_getElem (by simp [Valence.nsub]) fun i hi hj => ?_
    rw [List.getElem_map,List.getElem_range,Valence.subAt_eq hj]
  rw [← enumerate,List.flatMap_map,newOrder]
  apply List.flatMap_congr
  intro j hj
  unfold readBlock nextPoints block
  rw [classB_eq,mapGet,List.toFinset_map]
  apply congrArg (cls G s.lev s.N s.r)
  apply Finset.image_congr
  intro u hu
  have h := Valence.mem_of_mem_subAt (List.mem_range.mp hj) (List.mem_toFinset.mp hu)
  exact get_fst_of_valid (transporter_spec eq G).1 (lt_of_mem_levList h)

private def prependCost (Δ N : ℕ) := 4*Δ + 2 + (N*(Valence.cE Δ + 4) + 2) + (N + 1)

def newOrderCost (Δ N : ℕ) :=
  14*N + 11 + Valence.subsCost Δ N + (N+1)^Δ * (prependCost Δ N + 2)

theorem newOrderCost_poly (Δ : ℕ) : Cslib.PolynomiallyBounded (newOrderCost Δ) := by
  unfold newOrderCost prependCost Valence.subsCost
  fun_prop

private theorem run_prepend (hg : G.ValidD s.Δ s.N) (t : PermData) (acc : List ℕ)
    {T : List ℕ} (hT : T.length ≤ s.Δ) :
    RunsWithin Ctx.empty (Machine.procedure.proc Ty.denote)
      (prependProg G s.lev s.r s.nextPoints t.1 acc T)
      (readBlock s G t T ++ acc) (prependCost s.Δ s.N) := by
  have limit : (mapGet t.1 T).length ≤ s.Δ := by simpa [mapGet] using hT
  have fresh : s.nextPoints.length ≤ s.N := length_levList_le _ _ _
  have small := (length_classB_le G s.lev s.r s.nextPoints (mapGet t.1 T)).trans fresh
  apply RunsWithin.mono
  case h =>
    run_step (Graph.RunsWithin.mapGetProg t.1 T)
    run_step (Valence.RunsWithin.classProg hg.deg s.lev s.r s.nextPoints limit)
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,prependCost]
    have := Nat.mul_le_mul_right (Valence.cE s.Δ + 4) fresh
    omega

private theorem run_fold (hg : G.ValidD s.Δ s.N) (eq : gs.denote s.N = s.group G) :
    RunsWithin Ctx.empty (Machine.procedure.proc Ty.denote)
      (.foldList (a := .list .nat) (b := .list .nat) (subsR s.Δ s.points).reverse []
        (prependProg G s.lev s.r s.nextPoints (s.transporter gs G).1))
      (s.newOrder gs G) (nsub s.Δ s.points * (prependCost s.Δ s.N + 1)) := by
  let t := s.transporter gs G
  let read := readBlock s G t
  have fold := (RunsWithin.foldList_inv (a' := .list .nat) (b' := .list .nat)
    (f := prependProg G s.lev s.r s.nextPoints t.1) (I := fun _ => True)
    (F := fun acc T => read T ++ acc) (c := prependCost s.Δ s.N)
    (subsR s.Δ s.points).reverse [] (fun acc _ T hT =>
      ⟨run_prepend hg t acc (Valence.mem_subsR.mp (List.mem_reverse.mp hT)).2,trivial⟩) trivial).1
  rw [List.length_reverse,foldl_append_flatMap read _ (fun _ _ => rfl),List.append_nil] at fold
  exact fold.of_eq (read_blocks eq)

theorem run_newOrderProg (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) :
    RunsWithin Ctx.empty (Machine.procedure.proc Ty.denote)
      (newOrderProg s.Δ s.N G s.lev s.r (s.transporter gs G))
      (s.newOrder gs G) (newOrderCost s.Δ s.N) := by
  apply RunsWithin.mono
  case h =>
    run_step (Graph.RunsWithin.levListProg s.N s.lev s.r)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Graph.RunsWithin.levListProg s.N s.lev (s.r+1))
    run_step (Valence.RunsWithin.subsProg s.Δ (nodup_levList s.r))
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact run_fold hg.valid eq
  case hc =>
    have old := length_levList_le s.lev s.N s.r
    have subset : Valence.subsCost s.Δ s.points.length ≤ Valence.subsCost s.Δ s.N := by
      unfold Valence.subsCost points
      gcongr
    have m := Valence.nsub_le s.Δ s.lev s.N s.r
    have total := Nat.mul_le_mul_right (prependCost s.Δ s.N + 2) m
    simp only [Prim.cost,Args.head_cons,newOrderCost,points,Valence.nsub,Nat.mul_add,Nat.mul_one,
      Nat.mul_two] at subset total ⊢
    omega

end Placement.Stage

#print axioms Placement.Stage.wf_newOrderProg
#print axioms Placement.Stage.run_newOrderProg
#print axioms Placement.Stage.newOrderCost_poly
