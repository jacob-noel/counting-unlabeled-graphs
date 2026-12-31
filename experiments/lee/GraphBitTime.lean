import LayerIO
import GraphForm

/-! # Compiling canonization on adjacency tables

The input consists only of the graph. Each row carries a tag, so the
serialized length already bounds the number of vertices. The same
degree bound controls the size of the canonical output.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost TM Machine Cslib Turing.MultiTapeTM

variable {Δ N : ℕ} {G : GraphData}

theorem graph_length_lower (hg : G.ValidD Δ N) : N ≤ (ser Ty.graph G).length := by
  have rows := serialized_tags (.list .nat) G.toList.reverse
  rw [List.length_reverse,Array.length_toList,hg.size] at rows
  simp only [Ty.graph,ser_array,List.length_append]
  exact rows.trans (Nat.le_add_right _ _)

/-- An entry needs a bit string, a delimiter, and its list tag.
The two remaining symbols per row start the row and end its list. -/
def graphLength (Δ N : ℕ) := N * (Δ * (N+1) + 2) + 1

theorem graphLength_poly (Δ : ℕ) : PolynomiallyBounded (graphLength Δ) := by
  unfold graphLength
  fun_prop

private theorem row_bound (hg : G.ValidD Δ N) (u : ℕ) :
    (ser (.list .nat) (nbrs G u)).length + 1 ≤ Δ * (N+1) + 2 := by
  have entry (v : ℕ) (hv : v ∈ nbrs G u) : (ser .nat v).length + 1 ≤ N+1 := by
    change (bits (toBits v) ++ [Sym.nd]).length + 1 ≤ _
    rw [List.length_append,length_bits,List.length_singleton]
    exact Nat.succ_le_succ ((Nat.succ_le_succ (length_toBits_le v)).trans (hg.lt u v hv))
  rw [ser_list,List.length_append,List.length_singleton,length_serElems]
  apply Nat.succ_le_succ
  apply Nat.succ_le_succ
  refine (Solver.sum_map_le_sum_map (nbrs G u) _ (fun _ => N+1) entry).trans ?_
  rw [GraphIso.sum_map_const]
  exact Nat.mul_le_mul_right _ (hg.deg u)

theorem graph_length_upper (hg : G.ValidD Δ N) :
    (ser Ty.graph G).length ≤ graphLength Δ N := by
  have row (xs : List ℕ) (hx : xs ∈ G.toList) :
      (ser (.list .nat) xs).length + 1 ≤ Δ * (N+1) + 2 := by
    obtain ⟨u,hu,rfl⟩ := List.getElem_of_mem hx
    have h : u < G.size := by simpa using hu
    simpa [nbrs,Array.getD,h] using row_bound hg u
  simp only [graphLength,Ty.graph,ser_array,List.length_append,length_serElems,
    List.length_singleton,List.map_reverse,List.sum_reverse]
  apply Nat.succ_le_succ
  refine (Solver.sum_map_le_sum_map G.toList _ (fun _ => Δ * (N+1) + 2) row).trans ?_
  rw [GraphIso.sum_map_const,Array.length_toList,hg.size]

/-- For each fixed degree bound, a polynomial trace bound in the graph
order suffices to realize the canonical representative in bit time. -/
theorem graph_poly_of_program (hd : 2 ≤ Δ)
    (p : (v : Ty → Type) → v Ty.graph → Rooted.Code v Ty.graph)
    (wf : ∀ x y, Prog.Wf true [⟨Ty.graph,x,y⟩] (p Ty.denote x) (p Lv y))
    {cost : ℕ → ℕ} (poly : PolynomiallyBounded cost)
    (runs : ∀ {n : ℕ} {g : GraphData}, g.ValidD Δ n →
      Rooted.Executes (p Ty.denote g) (graphForm Δ n g) (cost n)) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {n : ℕ} {g : GraphData}, g.ValidD Δ n →
        f (ser Ty.graph g) = ser Ty.graph (graphForm Δ n g) := by
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp poly
  have hc : PolynomiallyBounded (fun L => c*(L+1)^d) := by fun_prop
  suffices ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ g : GraphData, g.ValidD Δ g.size → ∃ y, y = graphForm Δ g.size g ∧
        f (ser Ty.graph g) = ser Ty.graph y by
    obtain ⟨f,hf,correct⟩ := this
    refine ⟨f,hf,?_⟩
    intro n g hg
    obtain rfl := hg.size
    obtain ⟨_,rfl,eq⟩ := correct g hg
    exact eq
  apply BitTime.program procedure p wf Ctx.empty.O hc (graphLength_poly Δ)
  intro g hg
  have hn := graph_length_lower hg
  obtain ⟨tr,exec,charge,_⟩ := runs hg
  rw [Trace.cost_empty] at charge
  refine ⟨_,tr,rfl,exec,charge.trans ((bound _).trans ?_),?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  · apply (graph_length_upper (graph_sound hd hg).1).trans
    unfold graphLength
    gcongr

end Placement
