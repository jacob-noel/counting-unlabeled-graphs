module

public import GraphCounting.Wilf.LocalDivisionCodec
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # A division-free determinant on coefficient words

The scalar step is Bird's matrix recurrence. Store the current matrix
in a square table, with one word per entry. A step refers to the
original matrix and the preceding table only. The matrix specification
and its correctness theorem are from Mathlib.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Determinant

open Finset BirdDet

abbrev Square (K : Type) := List (List K)
abbrev Entries (K : Type) := ℕ → ℕ → K

variable {X K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst)

def square (x : X) (n : ℕ) (a : Entries K) :=
  (List.range n).map fun i => (List.range n).map fun j => C.cap x (a i j)

def tailSum (x : X) (n i : ℕ) (v : ℕ → K) :=
  C.sum x ((List.range n).map fun k => if i < k then v k else C.nat x 0)

variable [Inhabited K]

def entry (s : Square K) (i j : ℕ) := (s.getD i []).getD j default

def step (x : X) (n : ℕ) (minus : K) (a : Entries K) (s : Square K) : Square K :=
  square C x n fun i j =>
    let d := tailSum C x n i fun k => entry s k k
    C.add x (C.mul x (C.mul x minus d) (a i j))
      (tailSum C x n i fun k => C.mul x (entry s i k) (a k j))

def compute (x : X) (n : ℕ) (minus : K) (a : Entries K) :=
  if n = 0 then C.nat x 1 else
    let last := (step C x n minus a)^[n-1] (square C x n a)
    C.mul x (C.pow x minus (n-1)) (entry last 0 0)

variable {x : X} {n : ℕ} {a : Entries K} {minus : K}

private theorem entry_square (f : ℕ → ℕ → A x)
    (ha : ∀ i < n, ∀ j < n, a i j = C.encode x (f i j))
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry (square C x n a) i j = C.encode x (f i j) := by
  rw [entry, square, List.getD_eq_getElem (n := i) _ _ (by simp [hi]),
    List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp [hj]),
    List.getElem_map, List.getElem_range, ha i hi j hj, Codec.cap,
    ite_eq_left (C.fits x _)]

omit [Inhabited K] in
theorem tailSum_eq (i : ℕ) {v : ℕ → K} (f : ℕ → A x)
    (h : ∀ k < n, v k = C.encode x (f k)) :
    tailSum C x n i v = C.encode x (BirdDet.sumFrom n (i+1) f) := by
  have interval (lo : ℕ) : BirdDet.sumFrom n lo f = ∑ k ∈ Ico lo n, f k := by
    induction lo using sumFrom_induct n with
    | step lo lt ih => rw [sumFrom_step _ _ _ lt, ih, sum_eq_sum_Ico_succ_bot lt]
    | stop lo ge => rw [sumFrom_stop _ _ _ ge, Ico_eq_empty ge, sum_empty]
  have gt : Ico (i+1) n = (range n).filter (i < ·) := by
    ext k
    rw [mem_Ico, mem_filter, mem_range]
    omega
  rw [interval, gt, sum_filter, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    ← C.sum_eq, List.map_map, tailSum]
  apply congrArg (C.sum x)
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  split
  · exact h k (List.mem_range.mp hk)
  · rw [C.nat_eq, Nat.cast_zero]

/-- Every table agrees with the corresponding iterate of the flat-array
algorithm from Mathlib. -/
theorem iterate_eq (B : Array (A x)) (hm : minus = C.encode x (-1))
    (ha : ∀ i < n, ∀ j < n, a i j = C.encode x (BirdDet.get n B i j))
    (k : ℕ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry ((step C x n minus a)^[k] (square C x n a)) i j =
      C.encode x (((stepEntry n B)^[k] (BirdDet.get n B)) i j) := by
  induction k generalizing i j with
  | zero => exact entry_square C _ ha hi hj
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (stepEntry n B), step]
    refine entry_square C _ ?_ hi hj
    intro p hp q hq
    let F := (stepEntry n B)^[k] (BirdDet.get n B)
    dsimp only
    rw [tailSum_eq C p (fun l => F l l) (fun _ hl => ih hl hl),
      tailSum_eq C p (fun l => F p l * BirdDet.get n B l q)
        (fun _ hl => by rw [ih hp hl, ha _ hl q hq, C.mul_eq]),
      hm, ha p hp q hq, C.mul_eq, C.mul_eq, C.add_eq, neg_one_mul, stepEntry_eq]

theorem compute_eq (M : Matrix (Fin n) (Fin n) (A x)) (hm : minus = C.encode x (-1))
    (ha : ∀ i j, a i.val j.val = C.encode x (M i j)) :
    compute C x n minus a = C.encode x M.det := by
  have arr := Matrix.ofArray_toArray M
  have read (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      a i j = C.encode x (BirdDet.get n M.toArray i j) := by
    rw [ha ⟨i,hi⟩ ⟨j,hj⟩, get_eq]
    rw [Matrix.ofArray_eq_of_getD] at arr
    exact congrArg (C.encode x) (congrArg (fun L => L ⟨i,hi⟩ ⟨j,hj⟩) arr.symm)
  have det := det_eq_birdDet M.toArray (Matrix.size_toArray M)
  rw [arr] at det
  rw [det, compute]
  cases n with
  | zero => rw [ite_eq_left rfl, C.nat_eq, Nat.cast_one, birdDet_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), birdDet_succ]
    simp only [Nat.add_sub_cancel]
    rw [iterate_eq C M.toArray hm read n (Nat.succ_pos _) (Nat.succ_pos _),
      hm, C.pow_eq, C.mul_eq]

end GraphCounting.Wilf.LocalDivision.Determinant
