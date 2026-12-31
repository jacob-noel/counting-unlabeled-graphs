module

public import GraphCounting.Wilf.DegreeCycleBlocks
public import GraphCounting.Wilf.CycleType
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Cycle type of the permutation on consecutive blocks

Within each listed block the second coordinate advances by one.
The first coordinate is therefore a complete invariant of each cycle,
including a one-vertex block.
-/

@[expose] public section

namespace GraphCounting.Wilf.Consecutive

open Finset

variable (L : List ℕ) {n : ℕ} (size : L.sum = n)

def perm : Equiv.Perm (Fin n) :=
  (labels L size).permCongr (Equiv.sigmaCongrRight fun i => finRotate L[i.val])

theorem perm_label (i : Fin L.length) (j : Fin L[i.val]) :
    perm L size (labels L size ⟨i,j⟩) = labels L size ⟨i,finRotate L[i.val] j⟩ := by
  rw [perm,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem perm_val (v : Fin n) : (perm L size v).val = nextLabel L v.val := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (labels L size).surjective v
  let : NeZero L[i.val] := j.neZero
  rw [perm_label,labels_val,labels_val,nextLabel_eq]
  simp only [label,finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod]

private theorem pow_label (i : Fin L.length) (j : Fin L[i.val]) (r : ℕ) :
    (perm L size ^ r) (labels L size ⟨i,j⟩) =
      labels L size ⟨i,(finRotate L[i.val])^[r] j⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,perm_label,Function.iterate_succ_apply']

theorem classOf_labels_iff (x y : Site L) :
    classOf (perm L size) (labels L size x) = classOf (perm L size) (labels L size y) ↔
      x.1 = y.1 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,t⟩ := y
  change _ ↔ i = k
  constructor
  · intro eq
    have same : (perm L size).SameCycle (labels L size ⟨i,j⟩) (labels L size ⟨k,t⟩) :=
      Quotient.exact eq
    obtain ⟨r,h⟩ := same.exists_nat_pow_eq
    rw [pow_label] at h
    exact (Sigma.mk.inj ((labels L size).injective h)).1
  · rintro rfl
    let : NeZero L[i.val] := j.neZero
    have step := classOf_pow (perm L size) (labels L size ⟨i,j⟩) (t-j).val
    rw [pow_label, ← finCycle_eq_finRotate_iterate,finCycle_apply,add_sub_cancel] at step
    exact step.symm

theorem cycleLen_label (i : Fin L.length) (j : Fin L[i.val]) :
    cycleLen (classOf (perm L size) (labels L size ⟨i,j⟩)) = L[i.val] := by
  let f (t : Fin L[i.val]) := labels L size ⟨i,t⟩
  have eq : vertices (classOf (perm L size) (labels L size ⟨i,j⟩)) = univ.image f := by
    ext v
    obtain ⟨⟨k,t⟩,rfl⟩ := (labels L size).surjective v
    rw [mem_vertices,classOf_labels_iff,mem_image]
    change k = i ↔ _
    constructor
    · rintro rfl
      exact ⟨t,mem_univ _,rfl⟩
    · rintro ⟨u,_,h⟩
      exact (Sigma.mk.inj ((labels L size).injective h)).1.symm
  have inj : Function.Injective f := by
    intro u v h
    exact eq_of_heq (Sigma.mk.inj ((labels L size).injective h)).2
  rw [cycleLen,eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

variable (pos : ∀ j ∈ L, 0 < j)

/-- List indices distinguish even blocks of equal length. -/
noncomputable def cycles : Fin L.length ≃ Cycles (perm L size) :=
  Equiv.ofBijective
    (fun i => classOf (perm L size) (labels L size ⟨i,⟨0,pos _ (List.getElem_mem i.isLt)⟩⟩)) (by
      constructor
      · exact fun _ _ eq => (classOf_labels_iff L size _ _).mp eq
      · intro C
        obtain ⟨⟨i,j⟩,eq⟩ := (labels L size).surjective C.out
        refine ⟨i,?_⟩
        rw [← classOf_out (perm L size) C, ← eq]
        exact (classOf_labels_iff L size _ _).mpr rfl)

include pos in
theorem type_perm : fullType (perm L size) = (L : Multiset ℕ) := by
  rw [fullType,← Multiset.map_univ_val_equiv (cycles L size pos),Multiset.map_map]
  have lengths : cycleLen ∘ cycles L size pos = L.get :=
    funext fun i => cycleLen_label L size i _
  rw [lengths,Fin.univ_val_map,List.ofFn_get]

end GraphCounting.Wilf.Consecutive
