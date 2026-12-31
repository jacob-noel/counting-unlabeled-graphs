import RootedLayers
import RelabelProg
import LayerMachine

/-! # Uniform trace bounds along the actual rooted recursion

Every step calls the labeler on the current graph. The placement
permutation determines the new labels. The generator lift uses the
new graph and the original coset answer. These bounds charge all
three calls, leaving the construction of the permutation itself
to be compiled.
-/

namespace Placement.Rooted

open GraphIso GraphIso.Graph Cost Machine Cslib

variable {s : Stage} {G : GraphData} {N Δ a b : ℕ} {lev : Array ℕ}

/-- Covers both the initialization and every subsequent list. -/
def room (Δ N : ℕ) := N + Valence.genBound Δ N + 1

theorem layers_short (hg : LayeredD Δ N G [a,b] lev) (ha : a < N) (hb : b < N)
    (ne : a ≠ b) (r : ℕ) : (layers N Δ lev a b G r).gens.length ≤ room Δ N := by
  cases r with
  | zero => exact Nat.le_add_left 1 _
  | succ r =>
    have h := layers_correct hg ha hb ne r
    exact (Stage.nextGenerators_length h.group).trans
      ((Nat.le_add_left _ N).trans (Nat.le_succ _))

def liftCost (Δ N : ℕ) :=
  Valence.outCost Δ N (Valence.domBound Δ N * Valence.domBound Δ N)

theorem run_lift {gs : GensData} (hg : LayeredD s.Δ s.N G [a,b] s.lev)
    (eq : gs.denote s.N = s.group G) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (Graph.stepOutProg (D := Ty.unit) s.N (s.placed gs G) s.lev s.r gs
        (Layer.raw s G gs).2) (s.nextGenerators gs G) (liftCost s.Δ s.N) := by
  have valid := (Stage.placed_layered hg eq).valid
  have small := (label_spec (Stage.input eq) (s.data G)).short
  have points : s.size ≤ Valence.domBound s.Δ s.N := Valence.domSize_le _ _ _ _
  have bound : (s.labels gs G).2.length ≤
      Valence.domBound s.Δ s.N * Valence.domBound s.Δ s.N :=
    small.trans (Nat.mul_le_mul points points)
  unfold Layer.raw
  rw [labelData_spec (Stage.input eq)]
  refine (Valence.RunsWithin.stepOutProg valid.deg s.lev s.r gs (D := Ty.unit)
    ((s.labels gs G).1,s.size,(s.labels gs G).2,())).mono ?_
  change Valence.outCost _ _ (s.labels gs G).2.length ≤ _
  unfold liftCost Valence.outCost
  gcongr

def Calls (s : Stage) (x : State) (budget : ℕ) : Prop :=
  RunsWithin Ctx.empty (procedure.proc Ty.denote)
    (Layer.entry s.Δ Ty.denote (Layer.payload s x.graph x.gens))
    (Layer.raw s x.graph x.gens) budget ∧
  RunsWithin Ctx.empty (procedure.proc Ty.denote)
    (relabelProg x.graph (s.placement x.gens x.graph)) (step s x).graph budget ∧
  RunsWithin Ctx.empty (procedure.proc Ty.denote)
    (Graph.stepOutProg (D := Ty.unit) s.N (step s x).graph s.lev s.r x.gens
      (Layer.raw s x.graph x.gens).2) (step s x).gens budget

theorem uniform_calls (Δ : ℕ) :
    ∃ budget : ℕ → ℕ, PolynomiallyBounded budget ∧
    ∀ {N G a b lev}, LayeredD Δ N G [a,b] lev → a < N → b < N → a ≠ b →
      ∀ r, Calls ⟨N,Δ,lev,r⟩ (layers N Δ lev a b G r) (budget N) := by
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp (visitCost_poly (Layer.sectionBound Δ))
  refine ⟨fun n => Layer.cost Δ c d (room Δ n) + (n*(4*Δ+8)+6) + liftCost Δ n,?_,?_⟩
  · have := Layer.cost_poly Δ c d
    unfold room liftCost Valence.outCost Valence.genBound Valence.domBound Valence.twinsCost
      Valence.liftCost Valence.cL Valence.cT
    fun_prop
  intro N G a b lev hg ha hb ne r
  have h := layers_correct hg ha hb ne r
  have len : N ≤ room Δ N := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  exact ⟨(Layer.run h.layered h.valid h.group bound len (layers_short hg ha hb ne r)).mono
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    (run_relabelProg h.layered.valid (Stage.placement_valid h.layered h.group)).mono
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),
    (run_lift h.layered h.group).mono (Nat.le_add_left _ _)⟩

end Placement.Rooted

#print axioms Placement.Rooted.uniform_calls
