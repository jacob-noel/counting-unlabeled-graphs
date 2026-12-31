module

public import GraphCounting.Wilf.LocalDivisionCode
public import GraphCounting.Wilf.LocalDivisionColumnTime
public import GraphCounting.Wilf.LocalDivisionDetTime

/-! # Reading the two kinds of edges in §10.3

The same four factors determine the ring values on both sides of the
network. The machines below operate on natural-number lists, with
complete types supplied as multiplicities and grid points as indices.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Finset Determinant Coloring
open GraphCounting.Wilf.Membership (M mem_partitions)

structure Data (K : Type) where
  minus : K
  normal : K
  kernel : ℕ → ℕ → ℕ → K
  outside : ℕ → K
  symbol : ℕ → ℕ → K

namespace Data

variable {X K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst) (x : X) (d : Data K)

def rowEntry (p : List ℕ) (i y j : ℕ) :=
  C.mul x (C.prod x (p.map fun r => d.symbol r y)) (d.kernel i y j)

def mixed (h : ℕ) (p u : List ℕ) (i j : ℕ) :=
  if i < u.length then rowEntry C x d p i (u.getD i 0) j
  else C.mul x d.normal (C.sum x ((List.range h).map fun y => rowEntry C x d p i y j))

def cycle (v : List ℕ) (r : ℕ) :=
  C.mul x (d.outside r) (C.prod x (v.map (d.symbol r)))

variable [Inhabited K]

def row (n h : ℕ) (w u : List ℕ) :=
  let p := Column.parts w
  C.mul x (C.nat x (M n p)) (C.mul x (C.prod x (p.map d.outside))
    (C.mul x (C.pow x d.normal u.length)
      (compute C x (n+1) d.minus (mixed C x d h p u))))

def kernelDet (n : ℕ) (v : List ℕ) :=
  C.mul x (C.pow x d.normal (n+1))
    (compute C x (n+1) d.minus (fun i j => d.kernel i (v.getD i 0) j))

def column (n : ℕ) (v w : List ℕ) :=
  Column.evaluate C x n (kernelDet C x d n v) (cycle C x d v) w

variable {n h : ℕ} {β : Type}

structure Realizes (F : Factors n β (A x)) (e : β ≃ Fin h) : Prop where
  minus : d.minus = C.encode x (-1)
  normal : d.normal = C.encode x F.normal
  kernel : ∀ i t j, d.kernel i.val (Code.grid e t) j.val = C.encode x (F.kernel i t j)
  outside : ∀ r, 0 < r → r ≤ n → d.outside r = C.encode x (F.outside r)
  symbol : ∀ r, 0 < r → r ≤ n → ∀ t, d.symbol r (Code.grid e t) = C.encode x (F.symbol r t)

omit [Inhabited K] in
theorem parts_of_shape (s : Shape n) :
    (Column.parts (List.ofFn (fun k => (multiplicity s k).val)) : Multiset ℕ) = s.val := by
  have full := (typePrefix.take_eq (List.ofFn (multiplicity s)) (by simp) s).mp
    List.take_length
  rw [List.length_ofFn, Multiset.filter_eq_self.mpr (fun _ hx =>
    (Multiset.le_sum_of_mem hx).trans_eq (mem_partitions.mp s.property).1)] at full
  rw [full, ← Column.parts_eq, List.map_ofFn]
  rfl

omit [Inhabited K] in
private theorem sum_grid [Fintype β] (e : β ≃ Fin h) (f : β → A x) {a : ℕ → K}
    (ha : ∀ t, a (Code.grid e t) = C.encode x (f t)) :
    C.sum x ((List.range h).map a) = C.encode x (∑ t, f t) := by
  let g : Fin h → A x := fun i => f (e.symm i)
  rw [← Fintype.sum_equiv e.symm g f (fun _ => rfl), ← List.sum_ofFn,
    ← C.sum_eq, List.ofFn_eq_map, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply congrArg (C.sum x)
  apply List.map_congr_left
  intro i _
  simpa only [Code.grid, Equiv.apply_symm_apply, Function.comp_apply, g] using ha (e.symm i)

namespace Realizes

variable {C x d} {F : Factors n β (A x)} {e : β ≃ Fin h} (R : Realizes C x d F e)

omit [Inhabited K] in
private theorem product (s : Shape n) (p : List ℕ) (hp : (p : Multiset ℕ) = s.val)
    (f : ℕ → A x) (g : ℕ → K) (hg : ∀ r, 0 < r → r ≤ n → g r = C.encode x (f r)) :
    C.prod x (p.map g) = C.encode x (cycleProduct f s.val) := by
  rw [← hp]
  change _ = C.encode x (p.map f).prod
  rw [← C.prod_eq, List.map_map]
  apply congrArg (C.prod x)
  apply List.map_congr_left
  intro r hr
  have h : r ∈ s.val := by rw [← hp]; exact hr
  obtain ⟨size,pos⟩ := mem_partitions.mp s.property
  exact hg r (pos _ h) ((Multiset.le_sum_of_mem h).trans_eq size)

include R

omit [Inhabited K] in
theorem rowEntry_eq (s : Shape n) (p : List ℕ) (hp : (p : Multiset ℕ) = s.val)
    (i : Fin (n+1)) (t : β) (j : Fin (n+1)) :
    rowEntry C x d p i.val (Code.grid e t) j.val = C.encode x (F.rows s i t j) := by
  rw [rowEntry, product (C := C) (x := x) s p hp (fun r => F.symbol r t) _
    (fun r a b => R.symbol r a b t), R.kernel, C.mul_eq]
  rfl

variable [Fintype β] [DecidableEq β]

omit [Inhabited K] [DecidableEq β] in
theorem partial_eq (s : Shape n) (p : List ℕ) (hp : (p : Multiset ℕ) = s.val)
    (u : List β) (i j : Fin (n+1)) :
    mixed C x d h p (u.map (Code.grid e)) i.val j.val =
      C.encode x (partialRows F.normal (F.rows s) u i j) := by
  rw [mixed, List.length_map, partialRows, Matrix.of_apply]
  by_cases hi : i.val < u.length
  · rw [ite_eq_left hi, dite_eq_left hi, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map, R.rowEntry_eq s p hp]
  · rw [ite_eq_right hi, dite_eq_right hi, R.normal,
      sum_grid C x e (fun y => F.rows s i y j) (fun y => R.rowEntry_eq s p hp i y j), C.mul_eq]
    rfl

theorem row_eq (s : Shape n) (u : List β) (le : u.length ≤ n+1) :
    row C x d n h (List.ofFn (fun k => (multiplicity s k).val)) (u.map (Code.grid e)) =
      C.encode x ((rowWords n β).value F.cell s u) := by
  rw [F.row_value s u le, row]
  dsimp only
  rw [compute_eq C _ R.minus (R.partial_eq s _ (parts_of_shape s) u),
    product (C := C) (x := x) s _ (parts_of_shape s) _ _ R.outside, R.normal, List.length_map, C.pow_eq,
    C.nat_eq, parts_of_shape, C.mul_eq, C.mul_eq, C.mul_eq]

omit [Inhabited K] [Fintype β] [DecidableEq β] in
theorem cycle_eq (y : Tuple n β) (r : ℕ) (a : 0 < r) (b : r ≤ n) :
    cycle C x d (List.ofFn fun i => Code.grid e (y i)) r = C.encode x (F.cycle y r) := by
  rw [cycle, R.outside r a b, Factors.cycle, ← List.prod_ofFn]
  have he :
      (List.ofFn fun i => Code.grid e (y i)).map (d.symbol r) =
        (List.ofFn fun i => F.symbol r (y i)).map (C.encode x) := by
    simp only [List.map_ofFn, Function.comp_def, R.symbol r a b]
  rw [he,C.prod_eq,C.mul_eq]

omit [Fintype β] [DecidableEq β] in
theorem kernelDet_eq (y : Tuple n β) :
    kernelDet C x d n (List.ofFn fun i => Code.grid e (y i)) = C.encode x (F.kernelDet y) := by
  rw [kernelDet, R.normal, C.pow_eq, compute_eq C (chosenRows F.kernel y) R.minus, C.mul_eq]
  · rfl
  · intro i j
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    exact R.kernel i (y i) j

theorem column_eq (hn : 0 < n) (y : Tuple n β) (w : List (Fin (n+1))) (le : w.length ≤ n) :
    column C x d n (List.ofFn fun i => Code.grid e (y i)) (w.map Fin.val) =
      C.encode x ((columnWords hn β).value F.cell y w) := by
  rw [column, R.kernelDet_eq]
  exact Column.evaluate_eq C hn F y _ (R.cycle_eq y) w le

end Realizes

end Data

end GraphCounting.Wilf.LocalDivision.Unrestricted
