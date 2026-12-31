module

public import GraphCounting.Wilf.LocalDivisionColumn
public import GraphCounting.Wilf.LocalDivisionTable
import GraphCounting.Wilf.Membership.PartitionTime

/-! # Uniform computation of the join edges

Starting with unary multiplicities, list the prescribed parts. The
machine computes their centralizer and the number of permutations
extending the prefix by binary integer arithmetic. The only ring data
it requests are the kernel determinant and individual power sums.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted.Column

open Turing.MultiTapeTM ComputableInPolyTime Types Coloring
open GraphCounting.Wilf.Membership (M partitions)
open GraphCounting.Wilf.Membership.PartitionWord (centralizer_poly)

variable {Y : Type} {input : Y ↪ List Bool} {n : Y → ℕ} {w : Y → List ℕ}

def parts (w : List ℕ) :=
  (List.range w.length).flatMap fun i => List.replicate (w.getD i 0) (i+1)

theorem parts_eq {n : ℕ} (w : List (Fin (n+1))) :
    (parts (w.map Fin.val) : Multiset ℕ) = typePrefix w := by
  have flat (l : List ℕ) (f : ℕ → List ℕ) :
      (l.flatMap f : Multiset ℕ) = (l.map fun i => (f i : Multiset ℕ)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]
  rw [parts, List.length_map, flat, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Multiset.coe_replicate, List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_map, List.get_eq_getElem]

theorem parts_poly (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun y => parts (w y)) input (encList encUnary) := by
  apply flatMapWithInput (range.comp hw.length_list')
  have i := snd input encUnary
  exact replicate (listGetDWithInput (hw.comp (fst input encUnary)) i 0) (unary_add' i (const 1))

def valid (n : ℕ) (w : List ℕ) :=
  let mass := (parts w).sum
  decide (w.length < n) && decide (mass ≤ n) &&
    (decide (mass = n) || decide (w.length < n - mass))

theorem valid_poly (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun y => valid (n y) (w y)) input encBool := by
  have mass := unary_sum.comp (parts_poly hw)
  have len := hw.length_list'
  exact bool_and' (bool_and' (unary_lt' len hn) (unary_le' mass hn))
    (bool_or' (unary_beq mass hn) (unary_lt' len (unary_sub' hn mass)))

theorem valid_eq {β : Type} {n : ℕ} (hn : 0 < n) (y : Tuple n β) (w : List (Fin (n+1))) :
    valid n (w.map Fin.val) = true ↔ (columnWords hn β).valid y w := by
  rw [column_valid, ← parts_eq]
  simp [valid, and_assoc]

variable {X K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst)
  {x : Y → X} {H : Y → ℕ → K} {k : Y → K} [Inhabited K]

def evaluate (x : X) (n : ℕ) (kernel : K) (H : ℕ → K) (w : List ℕ) :=
  let p := parts w
  let t := n-p.sum
  let count := prescribed n t p
  if p.sum ≤ n then
    C.mul x kernel (C.mul x (C.mul x (C.nat x count) (C.prod x (p.map H)))
      (lookup C x H w.length t))
  else C.nat x 0

theorem evaluate_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hk : ComputableInPolyTime k input dst)
    (hH : ComputableInPolyTime (fun p => H p.1 p.2) (encProd input encUnary) dst)
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun y => evaluate C (x y) (n y) (k y) (H y) (w y)) input dst := by
  have p := parts_poly hw
  have mass := unary_sum.comp p
  have t := unary_sub' hn mass
  have count := binary_div' (binary_factorial.comp hn)
    (binary_mul' (binary_factorial.comp t) (centralizer_poly p))
  have prod := C.prod_poly hx (mapWithInput p hH)
  exact ite_decide (unary_le' mass hn)
    (C.mul_poly hx hk (C.mul_poly hx (C.mul_poly hx (C.nat_poly hx count) prod)
      (lookup_poly C hx hH hw.length_list' t))) (C.nat_poly hx (const 0))

/-- Prefix sum in Lemma 10.1 for arbitrary power sums. A factor common
to every completion can be included, as for the row kernel in §10.3. -/
theorem evaluate_prefix {n : ℕ} {x : X} (kernel : A x) (f : ℕ → A x)
    (H : ℕ → K) (hH : ∀ r, 0 < r → r ≤ n → H r = C.encode x (f r))
    (w : List (Fin (n+1))) (le : w.length ≤ n) :
    evaluate C x n (C.encode x kernel) H (w.map Fin.val) =
      C.encode x (kernel * ∑ s ∈ partitions n with s.filter (· ≤ w.length) = typePrefix w,
        (M n s : A x) * cycleProduct f s) := by
  have mass := congrArg Multiset.sum (parts_eq w)
  rw [Multiset.sum_coe] at mass
  have product : C.prod x ((parts (w.map Fin.val)).map H) =
      C.encode x (cycleProduct f (typePrefix w)) := by
    rw [← parts_eq]
    change _ = C.encode x (((parts (w.map Fin.val)).map f).prod)
    rw [← C.prod_eq, List.map_map]
    apply congrArg (C.prod x)
    apply List.map_congr_left
    intro r hr
    have h : r ∈ typePrefix w := by rw [← parts_eq]; exact hr
    obtain ⟨pos,small⟩ := typePrefix.bounds w h
    exact hH r pos (small.trans le)
  rw [prefix_sum f n (fun _ h => (typePrefix.bounds w h).1)
    (fun _ h => (typePrefix.bounds w h).2), evaluate]
  dsimp only
  rw [mass, List.length_map, parts_eq]
  split
  · rw [product, lookup_eq C _ _ (f := f)
      (fun r a b => hH r (Nat.zero_lt_of_lt a) (b.trans (Nat.sub_le _ _))),
      C.nat_eq, C.mul_eq, C.mul_eq, C.mul_eq]
  · rw [C.nat_eq, Nat.cast_zero, mul_zero]

/-- The row-independent kernel and the power sums may come from
separate machines. Each is checked here at exactly the required arguments. -/
theorem evaluate_eq {n : ℕ} {x : X} {β : Type} [Fintype β] [DecidableEq β]
    (hn : 0 < n) (F : Factors n β (A x)) (y : Tuple n β)
    (H : ℕ → K) (hH : ∀ r, 0 < r → r ≤ n → H r = C.encode x (F.cycle y r))
    (w : List (Fin (n+1))) (le : w.length ≤ n) :
    evaluate C x n (C.encode x (F.kernelDet y)) H (w.map Fin.val) =
      C.encode x ((columnWords hn β).value F.cell y w) := by
  rw [evaluate_prefix C _ _ H hH w le, F.column_value hn y w le,
    prefix_sum (F.cycle y) n (fun _ h => (typePrefix.bounds w h).1)
      (fun _ h => (typePrefix.bounds w h).2)]

end GraphCounting.Wilf.LocalDivision.Unrestricted.Column
