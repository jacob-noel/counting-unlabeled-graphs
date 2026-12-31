import LabelMachine
import CanonicalAction

/-! # Running the labeling machine on graph layers

The input is the encoded induced group and attachment word of a
layer. The same machine works at every stage and for arbitrary
presentations of the prefix automorphism group.
-/

namespace Placement.Stage

open GraphIso GraphIso.Cost GraphIso.Graph GraphIso.TM Cslib Turing.MultiTapeTM

variable {s : Stage} {gs : GensData} {B : GraphData} {k : ℕ}

theorem data_size (s : Stage) (G : GraphData) : (s.data G).size = s.size := by
  simp [data,Valence.xArr,size,Valence.domSize,Valence.nsub]

theorem bounded (eq : gs.denote s.N = s.group B) (hk : Groups.BoundedSections k (s.group B)) :
    Groups.BoundedSections k ((s.generators gs).denote s.size) := by
  rw [generated eq]
  exact hk.of_surjective (s.induced B).rangeRestrict (s.induced B).rangeRestrict_surjective

def encoded (s : Stage) (gs : GensData) (G : GraphData) :=
  ser Solver.Ty.input (request s.size (s.generators gs) (WinData.ofPoints s.size s.window.1)
    (s.data G) (s.data G))

def result (s : Stage) (gs : GensData) (G : GraphData) :=
  let (t,H) := s.labels gs G
  ser Machine.Output (s.selected gs G,some (t,s.size,H,()))

theorem stage_poly (k : ℕ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {s : Stage} {gs : GensData} {B : GraphData},
        gs.denote s.N = s.group B → Groups.BoundedSections k (s.group B) →
        ∀ G, f (s.encoded gs G) = s.result gs G := by
  obtain ⟨f,poly,run⟩ := label_poly k
  refine ⟨f,poly,?_⟩
  intro s gs B eq hk G
  have ans := run (input eq) (bounded eq hk) (data_size s G)
  rw [labelData_spec (input eq)] at ans
  exact ans

end Placement.Stage

#print axioms Placement.Stage.stage_poly
