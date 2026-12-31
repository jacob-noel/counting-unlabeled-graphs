import LayerProgram
import StageBound

/-! # Bit cost of the layer program for a graph rooted at one edge -/

namespace Placement.Layer

open GraphIso GraphIso.Cost GraphIso.Graph GraphIso.TM Machine Cslib Turing.MultiTapeTM

def Valid (Δ : ℕ) (p : Data.denote) : Prop :=
  let (n,G,lev,r,gs) := p
  (∃ a b, LayeredD Δ n G [a,b] lev) ∧
    GensData.AllValid n gs ∧ GensData.denote n gs = AutR n G lev r

def value (Δ : ℕ) (p : Data.denote) : Machine.Output.denote :=
  let (n,G,lev,r,gs) := p
  raw ⟨n,Δ,lev,r⟩ G gs

/-- Supply graph data and a generating list for the current prefix.
The word and its labeling coset are produced in polynomial bit time
for each fixed degree bound, uniformly in the layer number. -/
theorem layer_poly (Δ : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {s : Stage} {a b : ℕ} {G : GraphData} {gs : GensData}, s.Δ = Δ →
        LayeredD s.Δ s.N G [a,b] s.lev → gs.AllValid s.N → gs.denote s.N = s.group G →
        f (ser Data (payload s G gs)) = s.result gs G := by
  obtain ⟨c,d,hc⟩ := polynomiallyBounded_iff_le.mp (visitCost_poly (sectionBound Δ))
  suffices ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ p, Valid Δ p → ∃ y, y = value Δ p ∧ f (ser Data p) = ser Machine.Output y by
    obtain ⟨f,poly,exec⟩ := this
    refine ⟨f,poly,?_⟩
    intro s a b G gs same h good eq
    subst Δ
    obtain ⟨_,rfl,ans⟩ := exec (payload s G gs) ⟨⟨a,b,h⟩,good,eq⟩
    exact ans.trans (output_eq eq)
  apply BitTime.program procedure (entry Δ) (entry_wf Δ) Ctx.empty.O
    (cost_poly Δ c d) (Stage.outputCost_poly Δ)
  rintro ⟨n,G,lev,r,gs⟩ ⟨⟨a,b,h⟩,good,eq⟩
  let s : Stage := ⟨n,Δ,lev,r⟩
  obtain ⟨hn,hgs⟩ := input_length (s := s) h.valid gs
  obtain ⟨tr,exec,charge,_⟩ := run (s := s) h good eq hc hn hgs
  rw [Trace.cost_empty] at charge
  refine ⟨raw s G gs,tr,rfl,exec,charge,?_⟩
  rw [output_eq (s := s) eq]
  exact Stage.result_bound (s := s) h eq hn

end Placement.Layer

#print axioms Placement.Layer.layer_poly
