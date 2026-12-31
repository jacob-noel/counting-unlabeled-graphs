import Pieces

/-! # Ordering the orbits of an invariant window

The search order inside an orbit can depend on the generators. We sort
each orbit and then sort the resulting lists. A point of an orbit
determines its entire sorted list, giving a common sequence of windows
even when two calls return different generating sets.
-/

namespace Placement

open GraphIso Equiv

variable {n u : ℕ} {gs hs : GensData} {pts : List ℕ}
    {G : Subgroup (Perm (Fin n))} {w : WinData} {os ps : List (List ℕ)}

private def ordered (os : List (List ℕ)) :=
  (os.map (List.insertionSort (· ≤ ·))).insertionSort (· ≤ ·)

private theorem ordered_perm (os : List (List ℕ)) :
    (ordered os).flatten.Perm os.flatten := by
  refine (List.perm_insertionSort _ _).flatten.trans ?_
  induction os with
  | nil => exact .nil
  | cons o os ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons]
    exact (List.perm_insertionSort _ _).append ih

private theorem ordered_spec (h : IsOrbitPartition G w os) :
    IsOrbitPartition G w (ordered os) := by
  refine ⟨(ordered_perm os).trans h.1, fun o ho => ?_⟩
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp ho)
  have p := List.perm_insertionSort (· ≤ ·) b
  refine ⟨fun e => (h.2 b hb).1 (List.Perm.eq_nil (e ▸ p.symm)), fun i hi j => ?_⟩
  exact p.mem_iff.trans ((h.2 b hb).2 i (p.mem_iff.mp hi) j)

private theorem distinct_orbits (hw : w.Valid n) (h : IsOrbitPartition G w os) :
    os.Nodup := by
  have nd := h.1.nodup_iff.mpr hw.nodup
  apply (List.nodup_flatten.mp nd).2.imp_of_mem
  intro o p ho _ disjoint e
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil o (h.2 o ho).1
  exact List.disjoint_left.mp disjoint hi (e ▸ hi)

private theorem sorted_part {o : List ℕ} (ho : o ∈ ordered os) : o.Pairwise (· ≤ ·) := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp ho)
  exact List.pairwise_insertionSort _ _

private theorem same_part (hw : w.Valid n) (h : IsOrbitPartition G w (ordered os))
    (h' : IsOrbitPartition G w (ordered ps)) {o : List ℕ} (ho : o ∈ ordered os) :
    o ∈ ordered ps := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil o (h.2 o ho).1
  have mem := h.1.mem_iff.mp (List.mem_flatten.mpr ⟨o,ho,hi⟩)
  obtain ⟨p,hp,hj⟩ := List.mem_flatten.mp (h'.1.mem_iff.mpr mem)
  have nd := (List.nodup_flatten.mp (h.1.nodup_iff.mpr hw.nodup)).1 o ho
  have nd' := (List.nodup_flatten.mp (h'.1.nodup_iff.mpr hw.nodup)).1 p hp
  have e : o = p := by
    apply List.Perm.eq_of_pairwise' (sorted_part ho) (sorted_part hp)
    exact (List.perm_ext_iff_of_nodup nd nd').mpr fun j =>
      ((h.2 o ho).2 i hi j).trans ((h'.2 p hp).2 i hj j).symm
  exact e.symm ▸ hp

/-- The orbit partition used by the recursive calls. -/
def orbitParts (n : ℕ) (gs : GensData) (pts : List ℕ) : List (List ℕ) :=
  ordered (Sims.orbitsModel n gs (WinData.ofPoints n pts))

variable (hw : (WinData.ofPoints n pts).Valid n) (vg : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (ptsSet n pts))

include hw vg inv

theorem orbitParts_spec :
    IsOrbitPartition (gs.denote n) (WinData.ofPoints n pts) (orbitParts n gs pts) :=
  ordered_spec (Sims.orbitsModel_spec vg hw inv)

theorem orbitParts_eq (vh : hs.AllValid n) (eq : gs.denote n = hs.denote n) :
    orbitParts n gs pts = orbitParts n hs pts := by
  have left := orbitParts_spec hw vg inv
  have right := orbitParts_spec hw vh (by rwa [← eq])
  rw [← eq] at right
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
    (List.pairwise_insertionSort _ _)
  exact (List.perm_ext_iff_of_nodup (distinct_orbits hw left) (distinct_orbits hw right)).mpr
    fun _ => ⟨same_part hw left right,same_part hw right left⟩

theorem orbitParts_transitive (hu : u ∈ pts) (h : (orbitParts n gs pts).length < 2) :
    ∀ j, j ∈ pts ↔ SameOrbit (gs.denote n) u j := by
  have part := orbitParts_spec hw vg inv
  have ne := part.ne_nil (List.ne_nil_of_mem hu)
  cases e : orbitParts n gs pts with
  | nil => exact (ne e).elim
  | cons o rest =>
    have er : rest = [] := by simpa [e] using h
    rw [e,er] at part
    exact part.transitive_of_singleton hu

theorem orbit_partition (many : 2 ≤ (orbitParts n gs pts).length) :
    Partition n gs pts (orbitParts n gs pts) := by
  have h := orbitParts_spec hw vg inv
  have spec := (Programs.seqInputs_of_isOrbitPartition hw h).1
  refine ⟨many,fun b hb => h.length_pos hb,fun b hb => ?_,fun b hb => (spec b hb).2.2,
    fun i => h.1.mem_iff.symm.trans List.mem_flatten,h.length_sum⟩
  exact WinData.valid_ofPoints (spec b hb).1 (spec b hb).2.1

end Placement

#print axioms Placement.orbitParts_eq
#print axioms Placement.orbitParts_transitive
#print axioms Placement.orbit_partition
