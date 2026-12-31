import WindowSelector
import Mathlib.Data.List.FinRange

/-! # Word length through the selector

Each output is a permutation of the input on the entire domain. Thus
even for an unbounded alphabet, the total serialized size is unchanged.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.TM

variable {n : ℕ} {gs : GensData} {pts : List ℕ} {x y : StrData}

private theorem as_tuple (hx : x.size = n) : x.toList = List.ofFn (x.denote n) := by
  apply List.ext_getElem
  · simp [hx]
  · intro i h _
    have hi : i < x.size := by simpa using h
    simp [StrData.denote,GraphIso.get,Array.getD,hi]

private theorem some_alphabet (hx : x.size = n) : x.Valid n (x.toList.sum + 1) := by
  refine ⟨hx,fun i hi => Nat.lt_succ_of_le (List.le_sum_of_mem ?_)⟩
  have h : i < x.size := hi.trans_eq hx.symm
  exact List.mem_iff_getElem.mpr ⟨i,by simpa using h,by simp [GraphIso.get,Array.getD,h]⟩

/-- Permuting positions preserves the sum of the individual symbol
lengths, including all array tags. -/
theorem Realized.serialized_length (h : Realized n gs x y) (hx : x.size = n) :
    (ser Ty.str y).length = (ser Ty.str x).length := by
  have hy := (h.size _ (some_alphabet hx)).size
  obtain ⟨g,_,act⟩ := h.acts
  have words : y.toList.Perm x.toList := by
    rw [as_tuple hy,as_tuple hx,show y.denote n = x.denote n ∘ g from funext act]
    exact g.ofFn_comp_perm _
  simp only [Ty.str,ser_array,List.length_append,length_serElems,List.map_reverse,List.sum_reverse]
  rw [(words.map (fun v => (ser .nat v).length + 1)).sum_eq]

/-- A request contains two copies of the input word. One already
suffices to pay for the entire selected output. -/
theorem select_bound (i : Input n gs pts) (hx : x.size = n) :
    (ser Ty.str (selectWindow n gs pts x).word).length ≤
      (ser Solver.Ty.input (request n gs (WinData.ofPoints n pts) x x)).length := by
  rw [(select_realizes i x).serialized_length hx]
  have prod (a b : Ty) (s : a.denote) (t : b.denote) :
      (ser (.prod a b) (s,t)).length = (ser a s).length + (ser b t).length :=
    List.length_append
  simp only [Solver.Ty.input,request,Ty.strs,prod]
  omega

end Placement

#print axioms Placement.select_bound
