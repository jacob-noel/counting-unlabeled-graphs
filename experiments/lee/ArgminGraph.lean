import LayerIO
import ConnectedForm
import GraphIso.Coherent.ListProg

/-! # Minimum over rooted graph forms

Each comparison uses the rows in their given order and the entries
in each row in their given order. The winner is the first occurrence
of the least table, just as in the definition of `connectedForm`.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost GraphIso.Coherent GraphIso.Programs GraphIso.Sims

variable {v : Ty → Type}

private def betterGraphProg (current next : v Ty.graph) : Rooted.Code v Ty.graph :=
  .bind (.op1 .arrayToList current) fun a =>
  .bind (.op1 .arrayToList next) fun b =>
  .bind (cmpLProg a b) fun order =>
  .bind (.op0 (.natLit 2)) fun greater =>
  .bind (.op2 .natEq order greater) fun improve =>
  .ite improve (.ret next) (.ret current)

def argminGraphProg (gs : v (.list Ty.graph)) : Rooted.Code v Ty.graph :=
  .caseList gs
    (.bind (.op0 .nil) fun empty => .op1 .arrayOfList empty)
    fun first rest => .foldList rest first betterGraphProg

theorem wf_argminGraphProg {U V : Ty → Type} {Γ : WfCtx U V}
    {gs : U (.list Ty.graph)} {hs : V (.list Ty.graph)}
    (hgs : ⟨.list Ty.graph,gs,hs⟩ ∈ Γ) :
    Prog.Wf true Γ (argminGraphProg gs) (argminGraphProg hs) := by
  unfold argminGraphProg
  refine .caseList hgs ?_ fun _ _ _ _ => .foldList (by simp) (by simp) fun _ _ _ _ => ?_
  · prog_wf
  · unfold betterGraphProg
    refine .bind (.prim _ (by prog_wf)) fun _ _ =>
      .bind (.prim _ (by prog_wf)) fun _ _ =>
      .bind (wfCmp_cmpL _ (List.Subset.refl _) _ _ _ _ (by simp) (by simp)) fun _ _ => ?_
    prog_wf

def argminGraphCost (Δ N m : ℕ) := m * (N * (14*Δ + 19) + 14) + 3

theorem argminGraphCost_poly (Δ : ℕ) {f : ℕ → ℕ} (h : Cslib.PolynomiallyBounded f) :
    Cslib.PolynomiallyBounded (fun N => argminGraphCost Δ N (f N)) := by
  unfold argminGraphCost
  fun_prop

theorem argminGraphCost_mono (Δ N : ℕ) {m k : ℕ} (h : m ≤ k) :
    argminGraphCost Δ N m ≤ argminGraphCost Δ N k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

variable {G H : GraphData} {gs : List GraphData} {Δ N : ℕ}

private def betterGraph (G H : GraphData) : GraphData :=
  if H.toList < G.toList then H else G

private theorem compare_graphs (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) :
    Rooted.Executes (betterGraphProg G H) (betterGraph G H) (N * (14*Δ + 19) + 13) := by
  have rows : ∀ row ∈ G.toList, row.length ≤ Δ := by
    intro row hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    have lt : i < G.size := by simpa using hi
    simpa [nbrs,Array.getD,lt] using hg.deg i
  unfold betterGraphProg betterGraph
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.cmpLProg rows H.toList)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    split
    next h =>
      exact RunsWithin.ite_pos (show decide (ord3 G.toList H.toList = 2) = true by
        simp [ord3_eq_two,h]) (RunsWithin.ret _)
    next h =>
      exact RunsWithin.ite_neg (show decide (ord3 G.toList H.toList = 2) = false by
        simp [ord3_eq_two,h]) (RunsWithin.ret _)
  case hc =>
    simp only [Prim.cost,Args.head_cons,Array.length_toList,hg.size,hh.size,Nat.mul_add]
    omega

private theorem first_comparison (G H : GraphData) (rest : List GraphData) :
    (G :: H :: rest).argmin Array.toList = (betterGraph G H :: rest).argmin Array.toList := by
  simp only [List.argmin,List.foldl_cons,List.argAux,betterGraph]
  split <;> rfl

private theorem scan_graphs (hg : G.ValidD Δ N) (valid : ∀ H ∈ gs, H.ValidD Δ N) :
    Rooted.Executes (.foldList (a := Ty.graph) (b := Ty.graph) gs G betterGraphProg)
      (((G :: gs).argmin Array.toList).getD #[]) (gs.length * (N * (14*Δ + 19) + 14)) := by
  induction gs generalizing G with
  | nil =>
    rw [List.length_nil,zero_mul]
    exact RunsWithin.foldList_nil
  | cons H rest ih =>
    have hh := valid H List.mem_cons_self
    have winner : (betterGraph G H).ValidD Δ N := by
      unfold betterGraph
      split <;> assumption
    have tail := ih winner (fun K hK => valid K (List.mem_cons_of_mem H hK))
    rw [first_comparison]
    refine (RunsWithin.foldList_cons (compare_graphs hg hh) tail).mono ?_
    rw [List.length_cons,Nat.succ_mul rest.length]
    omega

theorem run_argminGraphProg (valid : ∀ G ∈ gs, G.ValidD Δ N) :
    Rooted.Executes (argminGraphProg gs) ((gs.argmin Array.toList).getD #[])
      (argminGraphCost Δ N gs.length) := by
  cases gs with
  | nil =>
    refine (RunsWithin.caseList_nil (k := 2) ?_).mono (by simp [argminGraphCost])
    exact RunsWithin.bind_le (RunsWithin.prim _ _) (RunsWithin.prim_le rfl le_rfl) le_rfl
  | cons G rest =>
    have scan := scan_graphs (valid G List.mem_cons_self)
      (gs := rest) (fun K hK => valid K (List.mem_cons_of_mem G hK))
    refine (RunsWithin.caseList_cons scan).mono ?_
    rw [argminGraphCost,List.length_cons,Nat.succ_mul rest.length]
    omega

end Placement

#print axioms Placement.wf_argminGraphProg
#print axioms Placement.run_argminGraphProg
#print axioms Placement.argminGraphCost_poly
#print axioms Placement.argminGraphCost_mono
