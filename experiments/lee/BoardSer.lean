import LayerIO
import GraphCounting.Wilf.DegreeReflectionUniform

/-! # From adjacency boards to the solver alphabet and back

The outer list contains one cell tag per row and a final nil tag.
Within a row each Boolean contributes a cell tag and a value tag.
The reader uses these fixed widths on square boards, with an explicit
fallback for any word shorter than the requested position.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.TM
open GraphCounting.Wilf.Degrees.Reflection.Machine
open Turing.MultiTapeTM ComputableInPolyTime

private theorem list_ser_poly {a : Ty} {enc : a.denote ↪ List Bool}
    (h : ComputableInPolyTime (ser a) enc (encList (encFinite Sym))) :
    ComputableInPolyTime (ser (.list a)) (encList enc) (encList (encFinite Sym)) := by
  have tagged := cons' (const (Sym.tag .cons)) h
  exact listAppend' ((flatten (encFinite Sym)).comp tagged.map) (const [Sym.tag .nil])

theorem boardSer_poly : ComputableInPolyTime (ser (.list (.list .bool)))
    encBoard (encList (encFinite Sym)) :=
  list_ser_poly (a := .list .bool) (list_ser_poly (a := .bool) (of_finite _))

def boardRead (n : ℕ) (w : List Sym) : Board :=
  make n fun i j => decide (w.getD (i*(2*n+2) + 2*j + 2) .nd = .tag .tt)

theorem boardRead_poly {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Sym}
    (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src (encList (encFinite Sym))) :
    ComputableInPolyTime (fun x => boardRead (n x) (w x)) src encBoard := by
  unfold boardRead
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have row := unary_add' (unary_mul' (const 2) (hn.comp p.fst')) (const 2)
  have base := unary_mul' p.snd' row
  have col := unary_mul' (const 2) (snd (encProd src encUnary) encUnary)
  have pos := unary_add' (unary_add' base col) (const 2)
  exact decide_eq' (listGetDWithInput (hw.comp p.fst') pos .nd) (const (Sym.tag .tt))

/-! ## Indexing lists of fixed-width values -/

private theorem ser_cons (a : Ty) (x : a.denote) (xs : List a.denote) :
    ser (.list a) (x::xs) = .tag .cons :: (ser a x ++ ser (.list a) xs) := by
  rw [ser_list,serElems_cons,ser_list,List.cons_append,List.append_assoc]

private theorem ser_length {a : Ty} {xs : List a.denote} {k : ℕ}
    (width : ∀ x ∈ xs, (ser a x).length = k) :
    (ser (.list a) xs).length = xs.length * (k+1) + 1 := by
  induction xs with
  | nil => simp [ser]
  | cons x xs ih =>
    rw [ser_cons,List.length_cons,List.length_append,width _ List.mem_cons_self,
      ih (fun _ h => width _ (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul]
    omega

private theorem ser_get {a : Ty} {xs : List a.denote} {k i j : ℕ}
    (width : ∀ x ∈ xs, (ser a x).length = k)
    (hi : i < xs.length) (hj : j < k) (d : a.denote) :
    (ser (.list a) xs).getD (i*(k+1)+j+1) .nd = (ser a (xs.getD i d)).getD j .nd := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have len := width x List.mem_cons_self
    rw [ser_cons,List.getD_cons_succ]
    cases i with
    | zero =>
      have h : j < (ser a x).length := by rwa [len]
      rw [Nat.zero_mul,Nat.zero_add,List.getD_cons_zero,List.getD_eq_getElem _ _
        (by rw [List.length_append]; omega),List.getElem_append_left h,List.getD_eq_getElem _ _ h]
    | succ i =>
      rw [Nat.succ_mul,List.getD_cons_succ,List.getD_append_right _ _ _ _ (by omega),len,
        show i * (k+1) + (k+1) + j - k = i * (k+1) + j + 1 by omega]
      exact ih (fun _ h => width _ (List.mem_cons_of_mem _ h)) (Nat.lt_of_succ_lt_succ hi)

private theorem row_length (row : List Bool) :
    (ser (.list .bool) row).length = 2*row.length + 1 := by
  rw [ser_length (k := 1) (fun _ _ => rfl),Nat.mul_comm]

private theorem rows {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ row ∈ board G, (ser (.list .bool) row).length = 2*n+1 := by
  intro row h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  rw [row_length,List.length_ofFn]

theorem boardSer_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    (ser (.list (.list .bool)) (board G)).length = n*(2*n+2)+1 := by
  rw [ser_length (rows G)]
  simp only [board,List.length_ofFn]

/-- Offset into a square board. The leading row and entry tags each
account for one symbol before the Boolean itself. -/
theorem boardRead_ser {n : ℕ} (G : SimpleGraph (Fin n)) :
    boardRead n (ser (.list (.list .bool)) (board G)) = board G := by
  unfold boardRead
  apply make_eq
  intro i j
  have hi : i.val < (board G).length := by
    rw [board,List.length_ofFn]
    exact i.isLt
  let row := (board G).getD i.val []
  have width : row.length = n := by
    rw [show row = (board G)[i.val] from List.getD_eq_getElem _ _ hi]
    simp only [board,List.getElem_ofFn,List.length_ofFn]
  have hj : j.val < row.length := width.symm ▸ j.isLt
  have first := ser_get (a := .list .bool) (k := 2*n+1) (rows G) hi
    (j := 2*j.val+1) (by omega) []
  have second := ser_get (a := .bool) (k := 1) (fun _ _ => rfl) hj (j := 0) (by decide) false
  have bit (b : Bool) : decide ((ser .bool b).getD 0 .nd = .tag .tt) = b := by
    cases b <;> rfl
  rw [show i.val*(2*n+2)+2*j.val+2 = i.val*(2*n+1+1)+(2*j.val+1)+1 by ring,
    first,show 2*j.val+1 = j.val*(1+1)+0+1 by ring,second,bit]
  exact read_board G i j

end Placement

#print axioms Placement.boardSer_poly
#print axioms Placement.boardRead_poly
#print axioms Placement.boardSer_length
#print axioms Placement.boardRead_ser
