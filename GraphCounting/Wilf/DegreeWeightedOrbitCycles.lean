module

public import GraphCounting.Wilf.DegreeWeightLayoutCorrect
public import GraphCounting.Wilf.FourierMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-! # One contribution per cycle of the standard permutation

Each block has a single weak descent, from its last label back to its
first. This also selects each fixed point once. The supplied function
uses vertex labels, so the same scan works for arbitrary cycle weights.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Consecutive Insertion.Strip Fourier.Machine Finset
open Turing.MultiTapeTM ComputableInPolyTime

variable {n : ℕ}

private theorem last_label (L : List ℕ) (size : L.sum = n) (i : Fin L.length) (j : Fin L[i.val]) :
    (perm L size (labels L size ⟨i,j⟩)).val ≤ (labels L size ⟨i,j⟩).val ↔
      j.val + 1 = L[i.val] := by
  rw [perm_val,labels_val,nextLabel_eq]
  simp only [label,Nat.add_le_add_iff_left]
  by_cases eq : j.val + 1 = L[i.val]
  · rw [eq,Nat.mod_self]
    simp
  · rw [Nat.mod_eq_of_lt (show j.val + 1 < L[i.val] by omega)]
    omega

@[to_additive sum_blocks]
private theorem product_blocks {A : Type} [CommMonoid A] (L : List ℕ) (size : L.sum = n)
    (pos : ∀ j ∈ L, 0 < j) (y : Cycles (perm L size) → A) :
    (∏ i : Fin n, if (perm L size i).val ≤ i.val then y (classOf (perm L size) i) else 1) =
      ∏ c, y c := by
  rw [← Equiv.prod_comp (labels L size),Fintype.prod_sigma,← Equiv.prod_comp (cycles L size pos) y]
  refine prod_congr rfl fun i _ => ?_
  have hi := pos _ (List.getElem_mem i.isLt)
  let last : Fin L[i.val] := ⟨L[i.val]-1,by omega⟩
  rw [prod_eq_single_of_mem last (mem_univ _)]
  · rw [ite_eq_left ((last_label L size i last).mpr (by dsimp [last]; omega))]
    apply congrArg y
    exact (classOf_labels_iff L size _ _).mpr rfl
  · intro j _ ne
    refine ite_eq_right (fun le => ne (Fin.ext ?_))
    have := (last_label L size i j).mp le
    dsimp [last]
    omega

section Encoded

variable {K : Type} {dst : K ↪ List Bool}
    {A : ℕ → Type} [∀ m, CommRing (A m)] (C : LocalDivision.Codec encUnary A dst)

def encodedCycleProduct (m n : ℕ) (h : Header) (f : ℕ → K) : K :=
  C.prod m ((List.range n).map fun i =>
    if h.1.getD i 0 ≤ i then f i else C.nat m 1)

theorem encodedCycleProduct_time {X : Type} {src : X ↪ List Bool} {m n : X → ℕ} {h : X → Header}
    {f : X → ℕ → K}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2)
      (encProd src encUnary) dst) :
    ComputableInPolyTime (fun x => encodedCycleProduct C (m x) (n x) (h x) (f x)) src dst := by
  apply C.prod_poly hm
  apply mapWithInput (range.comp hn)
  have x := fst src encUnary
  have i := snd src encUnary
  exact ite_decide (unary_le' (listGetDWithInput (hh.fst'.comp x) i 0) i)
    hf (C.nat_poly (hm.comp x) (const 1))

theorem encodedCycleProduct_eq (m : ℕ) (b : Table.Sides n) (f : ℕ → K)
    (y : Cycles (Table.rep b.1) → A m)
    (ok : ∀ i : Fin n, f i.val = C.encode m (y (classOf (Table.rep b.1) i))) :
    encodedCycleProduct C m n (header b) f = C.encode m (∏ c, y c) := by
  let terms := fun i : ℕ => if (header b).1.getD i 0 ≤ i then f i else C.nat m 1
  let v := fun i : Fin n =>
    if (Table.rep b.1 i).val ≤ i.val then y (classOf (Table.rep b.1) i) else 1
  have data : (List.range n).map terms = (List.ofFn v).map (C.encode m) := by
    rw [List.map_ofFn]
    apply Reflection.Machine.range_map
    intro i
    simp only [Function.comp_apply,terms,v,header_image b i,ok i,C.nat_eq,Nat.cast_one]
    split <;> rfl
  rw [encodedCycleProduct,data,C.prod_eq,List.prod_ofFn]
  apply congrArg (C.encode m)
  unfold v
  clear data v ok
  revert y
  rw [Table.rep_eq]
  exact product_blocks _ _ (lengths_pos b.1)

end Encoded

def cycleProduct (m n : ℕ) (h : Header) (f : ℕ → List ℕ) : List ℕ :=
  encodedCycleProduct baseCodec m n h f

theorem cycleProduct_time {X : Type} {src : X ↪ List Bool} {m n : X → ℕ} {h : X → Header}
    {f : X → ℕ → List ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2)
      (encProd src encUnary) (encList encNat)) :
    ComputableInPolyTime (fun x => cycleProduct (m x) (n x) (h x) (f x)) src (encList encNat) :=
  encodedCycleProduct_time baseCodec hm hn hh hf

theorem cycleProduct_eq (m : ℕ) (b : Table.Sides n) (f : ℕ → List ℕ)
    (y : Cycles (Table.rep b.1) → Scalar m)
    (ok : ∀ i : Fin n, f i.val = baseCodec.encode m (y (classOf (Table.rep b.1) i))) :
    cycleProduct m n (header b) f = baseCodec.encode m (∏ c, y c) :=
  encodedCycleProduct_eq baseCodec m b f y ok

def seriesCycleProduct (m n : ℕ) (h : Header) (f : ℕ → Word) : Word :=
  encodedCycleProduct codec m n h f

theorem seriesCycleProduct_time {X : Type} {src : X ↪ List Bool} {m n : X → ℕ} {h : X → Header}
    {f : X → ℕ → Word}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2)
      (encProd src encUnary) encWord) :
    ComputableInPolyTime (fun x => seriesCycleProduct (m x) (n x) (h x) (f x)) src encWord :=
  encodedCycleProduct_time codec hm hn hh hf

theorem seriesCycleProduct_eq (m : ℕ) (b : Table.Sides n) (f : ℕ → Word)
    (y : Cycles (Table.rep b.1) → Value m)
    (ok : ∀ i : Fin n, f i.val = codec.encode m (y (classOf (Table.rep b.1) i))) :
    seriesCycleProduct m n (header b) f = codec.encode m (∏ c, y c) :=
  encodedCycleProduct_eq codec m b f y ok

def cycleTotal (n : ℕ) (h : Header) (f : ℕ → ℕ) : ℕ :=
  ((List.range n).map fun i => if h.1.getD i 0 ≤ i then f i else 0).sum

theorem cycleTotal_time {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {h : X → Header}
    {f : X → ℕ → ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2)
      (encProd src encUnary) encUnary) :
    ComputableInPolyTime (fun x => cycleTotal (n x) (h x) (f x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have x := fst src encUnary
  have i := snd src encUnary
  exact ite_decide (unary_le' (listGetDWithInput (hh.fst'.comp x) i 0) i) hf (const 0)

theorem cycleTotal_eq (b : Table.Sides n) (f : ℕ → ℕ)
    (y : Cycles (Table.rep b.1) → ℕ)
    (ok : ∀ i : Fin n, f i.val = y (classOf (Table.rep b.1) i)) :
    cycleTotal n (header b) f = ∑ c, y c := by
  rw [cycleTotal,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,sum_range]
  simp only [header_image b,ok]
  clear ok
  revert y
  rw [Table.rep_eq]
  exact sum_blocks _ _ (lengths_pos b.1)

end GraphCounting.Wilf.Degrees.Reserve.Machine
