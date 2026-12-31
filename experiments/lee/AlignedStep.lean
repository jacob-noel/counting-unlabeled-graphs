import Aligned
import RelabelGraph
import StageLift

/-! # A step preserves full isomorphism and extends literal agreement

The two steps can start with different generator lists. Prefix
agreement identifies their groups. The labelers then see the same
attachment data and the actual new vertex orders put all new edges
in the same positions.
-/

namespace Placement.Stage

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

variable {s : Stage} {G H : GraphData} {gs hs : GensData} {roots : List ℕ}
    {p : Perm (Fin s.N)}

theorem aligns (hg : LayeredD s.Δ s.N G roots s.lev) (eq : gs.denote s.N = s.group G) :
    Aligned s.N s.lev (s.placed gs G) G (s.perm gs G) :=
  ⟨fun _ hu => perm_level hg eq hu,fun _ _ hu hv =>
    relabel_adj hg.valid (placement_valid hg eq) hu hv⟩

theorem advance_same (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots s.lev)
    (left : gs.denote s.N = s.group G) (right : hs.denote s.N = s.group H)
    (old : s.Prefix G H) (related : Aligned s.N s.lev G H p) :
    Stage.Prefix {s with r := s.r + 1} (s.placed gs G) (s.placed hs H) := by
  have right' := right.trans old.group_eq.symm
  have iso := restrict_aligned (s := s) related
  have same := (iso.invariant hg hh (Prefix.self s G) old left right').1
  intro u v hu hv
  have l := aligns hg left
  have r := aligns hh right
  exact (relabel_edgeR hg.valid (placement_valid hg left) l.level (s.r+1) hu hv).trans
    ((next_edges hg hh (Prefix.self s G) old left right' same hu hv).trans
      (relabel_edgeR hh.valid (placement_valid hh right) r.level (s.r+1) hu hv).symm)

end Placement.Stage
