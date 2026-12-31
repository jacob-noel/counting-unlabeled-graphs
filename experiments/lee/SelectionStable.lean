import SelectionPass

/-! # Invariance across the block-kernel branches

Match the winning branch of the first run to some branch of the second.
The two passes then agree on every part of the window. Reversing the
comparison gives equality of the minima without choosing consistent
representatives in different runs.
-/

namespace Placement

open GraphIso Equiv

variable {n fuel : ℕ} {gs hs : GensData} {pts : List ℕ} {x y : StrData}
    {g : Perm (Fin n)} {p q : Pieces}

private theorem compare_min (i : Input n gs pts) (j : Input n hs pts)
    (eq : gs.denote n = hs.denote n) (left : Sound n gs pts p) (right : Sound n hs pts q)
    (group : p.gens.denote n = q.gens.denote n) (parts : p.parts = q.parts)
    (room : pts.length ≤ fuel+1)
    (stable : ∀ b ∈ p.parts, Stable n b (visit n fuel))
    (hg : g ∈ gs.denote n) (xy : Matches (ptsSet n pts) g (x.denote n) (y.denote n)) :
    key pts (combine n (visit n fuel) q pts y).word ≤
      key pts (combine n (visit n fuel) p pts x).word := by
  obtain ⟨r,hr,first,_⟩ := chosen left.nonempty (branch n (visit n fuel) p x) pts
  obtain ⟨s,hs',second,best⟩ := chosen right.nonempty (branch n (visit n fuel) q y) pts
  have prod : g * r.denote n ∈ hs.denote n := eq ▸ (gs.denote n).mul_mem hg (left.mem r hr)
  obtain ⟨t,ht,htg⟩ := right.cover _ prod
  let u := (t.denote n)⁻¹ * (g * r.denote n)
  have matchU (b) (hb : b ∈ p.parts) :
      Matches (ptsSet n b) u ((x.comp r).denote n) ((y.comp t).denote n) := by
    intro v hv
    have mem : v ∈ ptsSet n pts := (left.partition.union v.val).mpr ⟨b,hb,hv⟩
    simp only [StrData.denote_comp (left.rep r hr),StrData.denote_comp (right.rep t ht)]
    simpa [u] using xy _ (i.inv _ (left.mem r hr) v mem)
  have same := pass_stable left.inputs (fun b hb => right.inputs b (parts ▸ hb))
    (fun b hb => visit_realizes (by have := left.partition.shorter hb; omega))
    stable group (show u ∈ p.gens.denote n by rw [group]; exact htg) matchU
  simp only [combine,first,second]
  refine (best t ht).trans (le_of_eq ?_)
  apply (key_eq j.valid).mpr
  intro v hv
  obtain ⟨b,hb,hv⟩ := (left.partition.union v.val).mp hv
  unfold branch
  rw [← parts]
  exact (same b hb (show v ∈ ptsSet n b from hv)).symm

private theorem singleton (i : Input n gs pts) (small : pts.length ≤ 1)
    (hg : g ∈ gs.denote n) (xy : Matches (ptsSet n pts) g (x.denote n) (y.denote n)) :
    Set.EqOn (x.denote n) (y.denote n) (ptsSet n pts) := by
  intro v hv
  have fixed : g v = v := by
    have mem := i.inv _ hg v hv
    apply Fin.ext
    change (g v).val ∈ pts at mem
    change v.val ∈ pts at hv
    cases pts with
    | nil => simp at hv
    | cons a rest =>
      have empty : rest = [] := by simpa using small
      simp only [empty,List.mem_singleton] at hv mem
      exact mem.trans hv.symm
  exact (xy v hv).trans (congrArg _ fixed)

theorem visit_stable (room : pts.length ≤ fuel) : Stable n pts (visit n fuel) := by
  induction fuel generalizing pts with
  | zero =>
    intro gs hs x y g i _ _ hg xy
    exact singleton i (by omega) hg xy
  | succ fuel ih =>
    intro gs hs x y g i j eq hg xy
    simp only [visit]
    split
    next small => exact singleton i small hg xy
    next large =>
      have big : 2 ≤ pts.length := by omega
      have left := cut_sound i big
      have right := cut_sound j big
      obtain ⟨group,parts⟩ := cut_same i j big eq
      apply (key_eq i.valid).mp
      apply le_antisymm
      · refine compare_min j i eq.symm right left group.symm parts.symm room
          (fun b hb => ih (by have := right.partition.shorter hb; omega))
          (g := g⁻¹) (by rw [← eq]; exact (gs.denote n).inv_mem hg) ?_
        intro v hv
        simpa using (xy _ (i.inv _ ((gs.denote n).inv_mem hg) v hv)).symm
      · exact compare_min i j eq left right group parts room
          (fun b hb => ih (by have := left.partition.shorter hb; omega)) hg xy

end Placement

#print axioms Placement.visit_stable
