import MaskBoard
import Mathlib.Data.List.NodupEquivFin

/-! # Attaching the private leaves of §11.1

A pair `(i,0)` represents vertex `i`, and the positive tags in its
block represent its private leaves. The list of pairs supplies the
same indexing for both coordinates of the new adjacency matrix.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open Turing.MultiTapeTM ComputableInPolyTime
open GraphCounting.Wilf.Degrees.Reflection.Machine

private def tags (n : ℕ) (colors : List Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    (List.range (leaves (colors.getD i false) + 1)).map (Prod.mk i)

private def entry (B : Board) (a b : ℕ × ℕ) : Bool :=
  if a.2 = 0 then
    if b.2 = 0 then read B a.1 b.1 else decide (a.1 = b.1)
  else
    if b.2 = 0 then decide (b.1 = a.1) else false

private def attachBoard (n : ℕ) (colors : List Bool) (B : Board) : Board :=
  let t := tags n colors
  make t.length fun i j => entry B (t.getD i (0,0)) (t.getD j (0,0))

def leafBoard (n : ℕ) (B : Board) : Board :=
  let colors := (List.range n).map (color n B)
  attachBoard n colors (masked n colors B)

noncomputable section Correctness

open scoped Classical
variable {n : ℕ} {c : Fin n → Bool}

private def tag : Nodes c → ℕ × ℕ
  | .inl i => (i.val,0)
  | .inr ⟨i,j⟩ => (i.val,j.val+1)

private theorem tag_inj : Function.Injective (tag (c := c)) := by
  rintro (i|⟨i,u⟩) (j|⟨j,v⟩) h
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst h))
  · simp [tag] at h
  · simp [tag] at h
  · have eq : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    have hv : u = v := Fin.ext (Nat.succ.inj (congrArg Prod.snd h))
    rw [hv]

private theorem tags_nodup (n : ℕ) (colors : List Bool) : (tags n colors).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ =>
    List.nodup_range.map (fun _ _ eq => congrArg Prod.snd eq),?_⟩
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j _ _ ne a left right
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨_,_,eq⟩ := List.mem_map.mp right
  exact ne (congrArg Prod.fst eq.symm)

private theorem leaves_at (c : Fin n → Bool) (i : Fin n) :
    leaves ((List.ofFn c).getD i.val false) = leaves (c i) := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem tag_mem (x : Nodes c) : tag x ∈ tags n (List.ofFn c) := by
  cases x with
  | inl i =>
    exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩⟩
  | inr y =>
    obtain ⟨i,j⟩ := y
    refine List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,
      List.mem_map.mpr ⟨j.val+1,List.mem_range.mpr ?_,rfl⟩⟩
    rw [leaves_at]
    exact Nat.succ_lt_succ j.isLt

private def tagged (c : Fin n → Bool) : Nodes c ≃ {a // a ∈ tags n (List.ofFn c)} :=
  Equiv.ofBijective (fun x => ⟨tag x,tag_mem x⟩) (by
    refine ⟨fun _ _ h => tag_inj (congrArg Subtype.val h),?_⟩
    rintro ⟨a,ha⟩
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    let u : Fin n := ⟨i,List.mem_range.mp hi⟩
    cases j with
    | zero => exact ⟨.inl u,Subtype.ext rfl⟩
    | succ j =>
      have lt : j < leaves ((List.ofFn c).getD u.val false) :=
        Nat.lt_of_succ_lt_succ (List.mem_range.mp hj)
      rw [leaves_at] at lt
      exact ⟨.inr ⟨u,⟨j,lt⟩⟩,Subtype.ext rfl⟩)

private def numbering (c : Fin n → Bool) : Nodes c ≃ Fin (tags n (List.ofFn c)).length :=
  (tagged c).trans ((tags_nodup n (List.ofFn c)).getEquiv _).symm

private theorem numbered (x : Nodes c) :
    (tags n (List.ofFn c)).getD (numbering c x).val (0,0) = tag x := by
  rw [List.getD_eq_getElem _ _ (numbering c x).isLt]
  exact congrArg Subtype.val
    (((tags_nodup n (List.ofFn c)).getEquiv _).apply_symm_apply (tagged c x))

private theorem entry_eq (G : SimpleGraph (Fin n)) (x y : Nodes c) :
    entry (board G) (tag x) (tag y) = true ↔ (attached c G).Adj x y := by
  rcases x with i|⟨i,u⟩ <;> rcases y with j|⟨j,v⟩ <;>
    simp [entry,tag,read_board,attached,Fin.val_inj]

private theorem attach_spec (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), attachBoard n (List.ofFn c) (board G) = board H ∧
      Nonempty (attached c G ≃g H) := by
  let e := SimpleGraph.Iso.map (numbering c) (attached c G)
  refine ⟨_,_,?_,⟨e⟩⟩
  apply make_eq
  intro i j
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_iff,e.map_adj_iff]
  simp only [e,SimpleGraph.Iso.map_apply,numbered,entry_eq]

theorem leafBoard_spec (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), leafBoard n (board G) = board H ∧ Nonempty (encode G ≃g H) := by
  have colors : (List.range n).map (color n (board G)) = List.ofFn (paint G) :=
    range_map (color_eq G)
  simp only [leafBoard,colors,masked_board]
  exact attach_spec (transform (paint G) G) (paint G)

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ}
  {colors : X → List Bool} {B : X → Board} {a b : X → ℕ × ℕ}

private abbrev encTag := encProd encUnary encUnary

private theorem tags_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime colors src (encList encBool)) :
    ComputableInPolyTime (fun x => tags (n x) (colors x)) src (encList encTag) := by
  apply flatMapWithInput (range.comp hn)
  have i := snd src encUnary
  have side := listGetDWithInput (hc.comp (fst src encUnary)) i false
  have size := unary_add' (side.ite (const 3) (const 2)) (const 1)
  apply mapWithInput (range.comp size)
  exact (i.comp (fst _ encUnary)).prod (snd _ encUnary)

private theorem entry_time (hB : ComputableInPolyTime B src encBoard)
    (ha : ComputableInPolyTime a src encTag) (hb : ComputableInPolyTime b src encTag) :
    ComputableInPolyTime (fun x => entry (B x) (a x) (b x)) src encBool := by
  have row := unary_beq ha.snd' (const 0)
  have col := unary_beq hb.snd' (const 0)
  exact ite_decide row
    (ite_decide col (read_time hB ha.fst' hb.fst') (decide_eq' ha.fst' hb.fst'))
    (ite_decide col (decide_eq' hb.fst' ha.fst') (const false))

private theorem attach_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime colors src (encList encBool))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => attachBoard (n x) (colors x) (B x)) src encBoard := by
  have ts := tags_time hn hc
  apply make_time ts.length_list'
  have p := fst (encProd src encUnary) encUnary
  have data := ts.comp p.fst'
  exact entry_time (hB.comp p.fst') (listGetDWithInput data p.snd' (0,0))
    (listGetDWithInput data (snd _ encUnary) (0,0))

theorem leafBoard_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => leafBoard (n x) (B x)) src encBoard := by
  have colors : ComputableInPolyTime
      (fun x => (List.range (n x)).map (color (n x) (B x))) src (encList encBool) := by
    apply mapWithInput (range.comp hn)
    have p := fst src encUnary
    exact color_time (hn.comp p) (hB.comp p) (snd _ encUnary)
  exact attach_time hn colors (masked_time hn colors hB)

end Time
end GraphCounting.Wilf.Degrees.Bounded.Machine

#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.leafBoard_spec
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.leafBoard_time
