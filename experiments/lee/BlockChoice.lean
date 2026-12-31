import GraphIso.Luks.MaxBlocks

/-! # Canonical block selection on an ordered window

Changing the generator list can change the point chosen to label each
block. The equality relation on labels is invariant. Sorting the list
of blocks therefore gives a common order for sequential placement.
-/

namespace Placement

open GraphIso GraphIso.Luks

variable {n u v : ℕ} {gs hs : GensData} {pts : List ℕ} {a b : Array ℕ}

/-- Invariance under a list of valid generators passes to any other
valid presentation of the group. -/
private theorem transfer_stable (w : Win n gs pts) (good : gs.AllValid n)
    (valid : hs.AllValid n) (eq : gs.denote n = hs.denote n)
    (stable : Stable gs pts a) : Stable hs pts a := by
  intro g hg i hi j hj h
  have mem : g.denote n ∈ gs.denote n := eq.symm ▸ GensData.mem_denote_of_mem hg
  have e := (stable_denote w good stable mem ⟨i,w.lt i hi⟩ hi).2 ⟨j,w.lt j hj⟩ hj h
  simpa only [PermData.val_denote_apply (valid g hg)] using e

/-- The invariant for the two runs of the maximal-block pass. -/
private structure Paired (n : ℕ) (gs hs : GensData) (pts : List ℕ) (a b : Array ℕ) : Prop where
  left : LabelsOK n pts a
  right : LabelsOK n pts b
  stableLeft : Stable gs pts a
  stableRight : Stable hs pts b
  same : ∀ i ∈ pts, ∀ j ∈ pts, get a i = get a j ↔ get b i = get b j

section Pass

variable (wg : Win n gs pts) (wh : Win n hs pts) (vg : gs.AllValid n) (vh : hs.AllValid n)
    (eq : gs.denote n = hs.denote n) (hu : u ∈ pts)

include wg wh vg vh eq hu

/-- Each closure is the finest invariant relation joining the pair.
Use the other closure as a competitor in each direction. -/
private theorem paired_closure (h : Paired n gs hs pts a b) (hv : v ∈ pts) :
    Paired n gs hs pts (closure gs pts a u v) (closure hs pts b u v) := by
  obtain ⟨la,sa,ca,ja,ma⟩ := closure_spec wg h.left h.stableLeft hu hv
  obtain ⟨lb,sb,cb,jb,mb⟩ := closure_spec wh h.right h.stableRight hu hv
  have ab : Coarser pts a b := fun i hi j hj => (h.same i hi j hj).mp
  have ba : Coarser pts b a := fun i hi j hj => (h.same i hi j hj).mpr
  have f := ma _ ⟨labelRel_equiv _,transfer_stable wh vh vg eq.symm sb⟩ (ab.trans cb) jb
  have g := mb _ ⟨labelRel_equiv _,transfer_stable wg vg vh eq sa⟩ (ba.trans ca) ja
  exact ⟨la,lb,sa,sb,fun i hi j hj => ⟨f i hi j hj,g i hi j hj⟩⟩

private theorem paired_step (h : Paired n gs hs pts a b) (hv : v ∈ pts) :
    Paired n gs hs pts (mbStep gs pts u a v) (mbStep hs pts u b v) := by
  have c := paired_closure wg wh vg vh eq hu h hv
  have one : oneClass (closure gs pts a u v) pts u = true ↔
      oneClass (closure hs pts b u v) pts u = true := by
    rw [oneClass_iff,oneClass_iff]
    exact forall_congr' fun i => forall_congr' fun hi => c.same i hi u hu
  simp only [mbStep,h.same v hv u hu,one]
  split_ifs <;> assumption

private theorem pass (l : List ℕ) (hl : ∀ i ∈ l, i ∈ pts) (h : Paired n gs hs pts a b) :
    Paired n gs hs pts (l.foldl (mbStep gs pts u) a) (l.foldl (mbStep hs pts u) b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons i rest ih =>
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      (paired_step wg wh vg vh eq hu h (hl i List.mem_cons_self))

private theorem paired_max :
    Paired n gs hs pts (maxLabels n gs pts u) (maxLabels n hs pts u) :=
  pass wg wh vg vh eq hu pts (fun _ hi => hi)
    ⟨labelsOK_discrete wg,labelsOK_discrete wh,stable_discrete wg,stable_discrete wh,
      fun _ _ _ _ => Iff.rfl⟩

/-- The partitions selected by the two passes coincide pointwise. -/
theorem maxLabels_partition (i : ℕ) (hi : i ∈ pts) (j : ℕ) (hj : j ∈ pts) :
    get (maxLabels n gs pts u) i = get (maxLabels n gs pts u) j ↔
      get (maxLabels n hs pts u) i = get (maxLabels n hs pts u) j :=
  (paired_max wg wh vg vh eq hu).same i hi j hj

end Pass

/-- A block can be recovered from any one of its points by filtering
the ordered window. This description forgets the choice of a leader. -/
private theorem block_iff (ok : LabelsOK n pts a) (B : List ℕ) :
    B ∈ blocksOf a pts ↔
      ∃ i ∈ pts, B = pts.filter (fun j => get a j == get a i) := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_blocksOf.mp h
    obtain ⟨mem,e⟩ := mem_leaders.mp hi
    exact ⟨i,mem,by rw [e]⟩
  · rintro ⟨i,hi,rfl⟩
    exact class_mem_blocksOf ok hi

private theorem distinct (nd : pts.Nodup) : (blocksOf a pts).Nodup := by
  apply List.Nodup.map_on _ (nd.filter _)
  intro i hi j _ e
  obtain ⟨mem,id⟩ := mem_leaders.mp hi
  have h : i ∈ pts.filter (fun x => get a x == i) := mem_class.mpr ⟨mem,id⟩
  rw [e] at h
  exact id.symm.trans (mem_class.mp h).2

private theorem perm_of_paired (nd : pts.Nodup) (h : Paired n gs hs pts a b) :
    (blocksOf a pts).Perm (blocksOf b pts) := by
  apply (List.perm_ext_iff_of_nodup (distinct nd) (distinct nd)).mpr
  intro B
  rw [block_iff h.left,block_iff h.right]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have e : pts.filter (fun j => get a j == get a i) =
      pts.filter (fun j => get b j == get b i) := by
    apply List.filter_congr
    intro j hj
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    exact h.same j hj i hi
  rw [e]

/-- Only the order in which the blocks are returned can change. -/
theorem maxBlocks_perm (wg : Win n gs pts) (wh : Win n hs pts)
    (vg : gs.AllValid n) (vh : hs.AllValid n) (eq : gs.denote n = hs.denote n) :
    (maxBlocks n gs pts).Perm (maxBlocks n hs pts) := by
  cases pts with
  | nil => exact List.Perm.refl _
  | cons i rest =>
    exact perm_of_paired wg.nodup (paired_max wg wh vg vh eq List.mem_cons_self)

/-- A generator-independent order for the recursive calls. -/
def orderedBlocks (n : ℕ) (gs : GensData) (pts : List ℕ) :=
  (maxBlocks n gs pts).insertionSort (· ≤ ·)

theorem orderedBlocks_eq (wg : Win n gs pts) (wh : Win n hs pts)
    (vg : gs.AllValid n) (vh : hs.AllValid n) (eq : gs.denote n = hs.denote n) :
    orderedBlocks n gs pts = orderedBlocks n hs pts := by
  have perm := maxBlocks_perm wg wh vg vh eq
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
    (List.pairwise_insertionSort _ _)
  exact (List.perm_insertionSort _ _).trans (perm.trans (List.perm_insertionSort _ _).symm)

/-- Compute the kernel directly on the original list. Sorting affects
the sequence of recursive calls alone. -/
theorem kernel_eq (wg : Win n gs pts) (wh : Win n hs pts)
    (vg : gs.AllValid n) (vh : hs.AllValid n) (eq : gs.denote n = hs.denote n) :
    blockKernel (gs.denote n) (maxBlocks n gs pts) =
      blockKernel (hs.denote n) (maxBlocks n hs pts) := by
  have perm := maxBlocks_perm wg wh vg vh eq
  ext g
  rw [mem_blockKernel,mem_blockKernel,eq]
  exact and_congr_right fun _ => forall_congr' fun _ => by rw [perm.mem_iff]

end Placement

#print axioms Placement.maxLabels_partition
#print axioms Placement.orderedBlocks_eq
#print axioms Placement.kernel_eq
