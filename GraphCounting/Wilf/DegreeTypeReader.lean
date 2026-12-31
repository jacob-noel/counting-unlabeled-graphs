module

public import GraphCounting.Wilf.DegreeTypeCut
public import GraphCounting.Wilf.ColoringPrefix

/-! # Reading a type edge in Table 11.1

The kernel determinant is shared with the cycle join. Setting the
cost marker to one gives the selected series at each length. Evaluate
the recurrence in the truncated ring before summing the coefficients.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def rowKernel (m n : ℕ) (ys : List ℕ) : Word :=
  Data.kernelDet codec m (data m) n ys

theorem rowKernel_eq {n : ℕ} (m : ℕ) (y : Tuple n (ZMod (Fourier.Machine.H m))) :
    rowKernel m n ((List.ofFn y).map ZMod.val) = enc m (kernelWeight (g m) y) := by
  rw [rowKernel, Data.kernelDet]
  change codec.mul m (codec.pow m (normal m) (n+1))
    (LocalDivision.Determinant.compute codec m (n+1) (minus m)
      (fun i j => column m i (((List.ofFn y).map ZMod.val).getD i 0) j)) = _
  rw [normal_eq, codec.pow_eq, LocalDivision.Determinant.compute_eq codec
    (LocalDivision.chosenRows (Fourier.kernel (g m)) y) (minus_eq m), codec.mul_eq]
  · rfl
  · intro i j
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_ofFn,
      column_cast m i j, ZMod.natCast_zmod_val]
    rfl

def typeResidue (m : ℕ) (bits : List Bool) (ys u : List ℕ) : ℕ :=
  residue m (codec.mul m (rowKernel m bits.length ys) (selectedPrefix m bits ys u))

section Time

variable {X : Type} {src : X ↪ List Bool} {m n : X → ℕ} {ys u : X → List ℕ}
    {bits : X → List Bool}

theorem rowKernel_time (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary)
    (hy : ComputableInPolyTime ys src (encList encUnary)) :
    ComputableInPolyTime (fun x => rowKernel (m x) (n x) (ys x)) src encWord :=
  efficient.kernelDet_poly codec hm hn hy

theorem typeResidue_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => typeResidue (m x) (bits x) (ys x) (u x)) src encNat := by
  have kernel := rowKernel_time hm (length_bits.comp hb) hy
  have table := selectedPrefix_time hm hb hy hu
  have read := residue_time.comp (hm.prod (codec.mul_poly hm kernel table))
  exact read

end Time

open scoped Classical

theorem typeResidue_eq {n : ℕ} (m k : ℕ) (bits : List Bool) (len : bits.length = n)
    (same : N m = n) (pos : 0 < n) (bound : ∀ d ∈ allowedSet bits, min d (n-1-d) ≤ k)
    (y : Tuple n (ZMod (Fourier.Machine.H m))) (u : List (Fin (n+1))) (le : u.length ≤ n) :
    typeResidue m bits ((List.ofFn y).map ZMod.val) (u.map Fin.val) =
      (Fourier.project n.factorial (Fourier.Machine.H m)
        ((columnWords pos (ZMod (Fourier.Machine.H m))).value
          (Table.column k (allowedSet bits) (same ▸ large m)) y u)).val := by
  subst same
  have wide : Fourier.degreeCap (N m) < Fourier.Machine.H m :=
    (Nat.le_add_right _ _).trans_lt (Fourier.Machine.wide m)
  have hs : ∀ d ∈ allowedSet bits, d < N m := fun _ e =>
    (Finset.mem_range.mp (Finset.mem_filter.mp e).1).trans_eq len
  let F := Table.typeFactors (allowedSet bits) (large m) y
  have cycle : F.cycle y = fun r =>
      Coloring.select (g m) (allowedSet bits) (Coloring.series (g m) (Fourier.Machine.z m) y) r 1 :=
    funext (Table.typeFactors_cycle (allowedSet bits) (large m) y)
  rw [typeResidue, len, rowKernel_eq, selectedPrefix_eq m bits y u le,
    ← cycle, codec.mul_eq, residue_eq, Table.columnWords_cut k (allowedSet bits) (large m) y
      wide hs bound pos u, F.column_value pos y u le,
    LocalDivision.Types.prefix_sum (F.cycle y) (N m) (fun _ h => (typePrefix.bounds u h).1)
      (fun _ h => (typePrefix.bounds u h).2)]
  rfl

end GraphCounting.Wilf.Degrees.Reserve.Machine
