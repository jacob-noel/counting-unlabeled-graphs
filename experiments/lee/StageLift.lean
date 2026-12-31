import StageOrder
import RelabelGraph
import GraphIso.Valence.Step

/-! # Lifting generators in the chosen coordinates

The labeling coset gives the stabilizer of the selected attachment
word. Once the graph is in the chosen coordinates this is exactly
the subgroup of the prefix group that extends to the next layer.
Lifting its generators and adding twin swaps therefore avoids a
second string-isomorphism computation.
-/

namespace Placement.Stage

open GraphIso GraphIso.Graph GraphIso.Sims Equiv
open GraphIso.Graph.Valence (nsub subSet)

variable {s : Stage} {G H : GraphData} {gs : GensData} {roots : List ℕ}

theorem Prefix.group_eq (same : s.Prefix H G) : s.group H = s.group G := by
  ext p
  rw [mem_AutR,mem_AutR]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun u => forall_congr' fun v =>
    forall_congr' fun hu => forall_congr' fun hv => ?_
  rw [same u v hu hv,same _ _ (act_lt p hu) (act_lt p hv)]

private theorem carries_value (c : s.Carries H G (s.old gs G)) {T : Finset ℕ}
    (ht : SubL s.lev s.Δ s.N s.r T) :
    xval H s.lev s.Δ s.N s.r T =
      xval G s.lev s.Δ s.N s.r (T.image (act (s.old gs G))) := by
  obtain ⟨count,edge⟩ := c T ht
  simp only [xval,count,edge]

/-- A prefix permutation preserves the selected word precisely when
its product with the transporter reads back that same word. -/
theorem stabilizer_of_carries (hg : G.ValidD s.Δ s.N) (eq : gs.denote s.N = s.group G)
    (same : s.Prefix H G) (c : s.Carries H G (s.old gs G)) :
    (s.stabilizer gs G).denote s.N = HR s.N H s.lev s.Δ s.r := by
  have ht := (transporter_reads hg eq).1
  ext p
  have coset := coset_iff hg eq (s.old gs G * p)
  rw [← mul_assoc,inv_mul_cancel,one_mul] at coset
  rw [coset,mem_HR,show AutR s.N H s.lev s.r = s.group G from same.group_eq]
  have cancel : s.old gs G * p ∈ s.group G ↔ p ∈ s.group G := by
    refine ⟨fun h => ?_, fun h => mul_mem ht h⟩
    have e := mul_mem (inv_mem ht) h
    rwa [← mul_assoc,inv_mul_cancel,one_mul] at e
  rw [cancel]
  apply and_congr_right
  intro hp
  have value {T : Finset ℕ} (hT : SubL s.lev s.Δ s.N s.r T) :
      xval H s.lev s.Δ s.N s.r (T.image (act p)) = xval H s.lev s.Δ s.N s.r T ↔
      xval G s.lev s.Δ s.N s.r (T.image (act (s.old gs G))) =
        xval G s.lev s.Δ s.N s.r (T.image (act (s.old gs G * p))) := by
    rw [carries_value c (subL_image hp hT),carries_value c hT,image_act_mul,eq_comm]
  constructor
  · intro read T hT
    apply (value hT).mpr
    obtain ⟨j,hj,rfl⟩ := Valence.exists_subSet (Valence.pairwise_levList s.lev s.N s.r)
      (fun u hu => mem_levList.mpr (hT.2.2 u hu)) hT.2.1
    exact ((transporter_reads hg eq).2 j hj).symm.trans (read j hj)
  · intro fix j hj
    rw [(transporter_reads hg eq).2 j hj]
    rcases (subSet s.Δ s.points j).eq_empty_or_nonempty with empty | ne
    · rw [empty,Finset.image_empty,Finset.image_empty]
    · have sub := Valence.subL_subSet hj ne
      exact (value sub).mp (fix _ sub)

/-- Read the graph in the coordinates chosen by the labeler. -/
def placed (s : Stage) (gs : GensData) (G : GraphData) : GraphData :=
  relabel G (s.placement gs G)

theorem placed_layered (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) :
    LayeredD s.Δ s.N (s.placed gs G) roots s.lev :=
  relabel_layered hg (placement_valid hg eq) (fun _ hu => perm_level hg eq hu)

theorem placed_relabels (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) : s.Relabels (s.placed gs G) G (s.perm gs G) :=
  ⟨fun _ hu => perm_level hg eq hu,fun _ _ hu hv =>
    relabel_edgeR hg.valid (placement_valid hg eq) (fun _ h => perm_level hg eq h) _ hu hv⟩

/-- Only the action of the old transporter is visible on the prefix.
That action belongs to the prefix automorphism group. -/
theorem placed_prefix (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) : s.Prefix (s.placed gs G) G := by
  have ht : s.old gs G ∈ s.group G := (transporter_reads hg.valid eq).1
  intro u v hu hv
  apply (relabel_edgeR hg.valid (placement_valid hg eq)
    (lev := s.lev) (fun _ h => perm_level hg eq h) s.r hu hv).trans
  change EdgeR G s.lev s.r (act (s.perm gs G) u) (act (s.perm gs G) v) ↔ _
  by_cases low : get s.lev u ≤ s.r ∧ get s.lev v ≤ s.r
  · rw [perm_old hg eq hu low.1,perm_old hg eq hv low.2]
    exact ht.2.2 u v hu hv
  · unfold EdgeR
    rw [perm_level hg eq hu,perm_level hg eq hv]
    exact iff_of_false (fun h => low ⟨h.2.1,h.2.2.1⟩) (fun h => low ⟨h.2.1,h.2.2.1⟩)

theorem placed_carries (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) : s.Carries (s.placed gs G) G (s.old gs G) := by
  intro T hT
  have image : T.image (act (s.old gs G)) = T.image (act (s.perm gs G)) := by
    apply Finset.image_congr
    intro u hu
    obtain ⟨lt,level⟩ := hT.2.2 u hu
    exact (perm_old hg eq lt level.le).symm
  rw [image]
  exact (placed_relabels hg eq).carries (placed_layered hg eq).valid hg.valid T hT

theorem stabilizer_HR (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) :
    (s.stabilizer gs G).denote s.N = HR s.N (s.placed gs G) s.lev s.Δ s.r :=
  stabilizer_of_carries hg.valid eq (placed_prefix hg eq) (placed_carries hg eq)

/-- Reuse the generators returned with the selected word, truncating
them to the prefix before lifting and adjoining the twin swaps. -/
def nextGenerators (s : Stage) (gs : GensData) (G : GraphData) : GensData :=
  stepOut s.N (s.placed gs G) s.lev s.r (s.labels gs G).2

theorem nextGenerators_spec (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group G) :
    (s.nextGenerators gs G).AllValid s.N ∧
      (s.nextGenerators gs G).denote s.N = AutR s.N (s.placed gs G) s.lev (s.r+1) :=
  nextGens_spec (placed_layered hg eq) (stabilizer_spec eq G).1 (stabilizer_HR hg eq)

/-- The generator bound is independent of the input list's length. -/
theorem nextGenerators_length (eq : gs.denote s.N = s.group G) :
    (s.nextGenerators gs G).length ≤ Valence.genBound s.Δ s.N := by
  have old := Valence.domSize_le s.Δ s.lev s.N s.r
  have new := length_levList_le s.lev s.N (s.r+1)
  simp only [nextGenerators,stepOut,List.length_append,List.length_map,Valence.genBound]
  exact Nat.add_le_add
    ((label_spec (input eq) (s.data G)).short.trans (Nat.mul_le_mul old old))
    ((length_twinGens_le _).trans (Nat.mul_le_mul new new))

end Placement.Stage

#print axioms Placement.Stage.stabilizer_HR
#print axioms Placement.Stage.nextGenerators_spec
#print axioms Placement.Stage.nextGenerators_length
