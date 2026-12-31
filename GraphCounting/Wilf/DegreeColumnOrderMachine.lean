module

public import GraphCounting.Wilf.DegreeColumnOrder
public import GraphCounting.Wilf.DegreeWeightLayoutCorrect
public import GraphCounting.Wilf.DegreeWeightLayoutTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Reading pattern columns in label order

Scanning the quadratic range of keys in order puts each column in its
prescribed place without relying on a choice of enumeration of a finite type.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def stripKey (n : ℕ) (B : RowBlock) : ℕ :=
  (if B.1 then n else 0) + B.2.getD 0 0

def columnKeys (n a : ℕ) (h : Header) : List ℕ :=
  (List.range (2*n*n)).filter fun k => (rowBlocks n a h).any fun B =>
    decide (stripKey n B = k / n) && isColumn h B (k % n)

section Correctness

open scoped Classical
variable {n a : ℕ} (b : Table.Sides n)

private theorem stripKey_eq (ha : 0 < a) (B : Block b.2 a) :
    stripKey n (rowBlock B) = (if B.1 then n else 0) + (vertex B ⟨0,ha⟩).val := by
  rw [stripKey,rowBlock,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ha),
    List.getElem_ofFn]

theorem columnKeys_eq (ha : 0 < a) :
    columnKeys n a (header b) =
      ((univ : Finset (AllColumns b.2 a)).image (columnKey ha)).sort (· ≤ ·) := by
  apply (List.pairwise_lt_range.filter _).eq_of_mem_iff (sortedLT_sort _).pairwise
  intro k
  simp only [List.mem_filter,List.mem_range,List.any_eq_true,(rowBlocks_perm b a).mem_iff,
    List.mem_map,mem_toList,mem_univ,true_and,Bool.and_eq_true,decide_eq_true_eq,
    mem_sort,mem_image]
  constructor
  · rintro ⟨_,_,⟨B,rfl⟩,first,valid⟩
    have pos := Nat.zero_lt_of_lt (vertex B ⟨0,ha⟩).isLt
    let v : Fin n := ⟨k % n,Nat.mod_lt k pos⟩
    obtain ⟨c,hc⟩ := (isColumn_iff b B v).mp valid
    refine ⟨⟨B,c⟩,?_⟩
    rw [stripKey_eq b ha] at first
    change ((if B.1 then n else 0) + (vertex B ⟨0,ha⟩).val)*n + c.val.val = k
    rw [first,hc,Nat.mul_comm _ n]
    exact Nat.div_add_mod k n
  · rintro ⟨c,rfl⟩
    refine ⟨columnKey_lt ha c,rowBlock c.1,⟨c.1,rfl⟩,?_,?_⟩
    · rw [columnKey_div,stripKey_eq b ha]
    · rw [columnKey_mod]
      exact (isColumn_iff b _ _).mpr ⟨c.2,rfl⟩

end Correctness

variable {X : Type} {src : X ↪ List Bool} {n a : X → ℕ} {h : X → Header} {B : X → RowBlock}

theorem stripKey_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encRowBlock) :
    ComputableInPolyTime (fun x => stripKey (n x) (B x)) src encUnary :=
  unary_add' (hB.fst'.ite hn (const 0)) (listGetDWithInput hB.snd' (const 0) 0)

theorem columnKeys_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader) :
    ComputableInPolyTime (fun x => columnKeys (n x) (a x) (h x)) src (encList encUnary) := by
  apply filterWithInput (range.comp (unary_mul' (unary_mul' (const 2) hn) hn))
  apply anyWithInput ((rowBlocks_time hn ha hh).comp (fst src encUnary))
  have p := fst (encProd src encUnary) encRowBlock
  have size := hn.comp p.fst'
  have block := snd (encProd src encUnary) encRowBlock
  exact bool_and' (decide_eq' (stripKey_time size block) (unary_div' p.snd' size))
    (isColumn_time (hh.comp p.fst') block (unary_mod' p.snd' size))

end GraphCounting.Wilf.Degrees.Reserve.Machine
