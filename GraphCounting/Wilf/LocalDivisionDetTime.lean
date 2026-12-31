module

public import GraphCounting.Wilf.LocalDivisionDet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-! # Polynomial bit time for the division-free determinant

At every iteration both side lengths of the table are the dimension
and each entry fits the ring's word bound.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Determinant

open Turing.MultiTapeTM ComputableInPolyTime

variable {X K Y : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst)
  {input : Y ↪ List Bool} {x : Y → X} {n i j : Y → ℕ} {minus : Y → K}
  {a : Y → Entries K} {s : Y → Square K}

def Efficient (input : Y ↪ List Bool) (dst : K ↪ List Bool) (a : Y → Entries K) :=
  ComputableInPolyTime (fun p => a p.1.1 p.1.2 p.2)
    (encProd (encProd input encUnary) encUnary) dst

theorem Efficient.get {Z : Type} {arg : Z ↪ List Bool} {y : Z → Y} {i j : Z → ℕ}
    (ha : Efficient input dst a) (hy : ComputableInPolyTime y arg input)
    (hi : ComputableInPolyTime i arg encUnary) (hj : ComputableInPolyTime j arg encUnary) :
    ComputableInPolyTime (fun z => a (y z) (i z) (j z)) arg dst :=
  ComputableInPolyTime.comp ha ((hy.prod hi).prod hj)

theorem square_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (ha : Efficient input dst a) :
    ComputableInPolyTime (fun y => square C (x y) (n y) (a y))
      input (encList (encList dst)) := by
  apply mapWithInput (range.comp hn)
  apply mapWithInput (range.comp (hn.comp (fst input encUnary)))
  exact C.cap_poly (hx.comp (fst' (fst _ encUnary))) ha

theorem square_bound (x : X) (n : ℕ) (a : Entries K) :
    (encList (encList dst) (square C x n a)).length ≤
      n * (2 * (n * (2 * C.width x + 1)) + 1) := by
  apply length_encList_le_mul (encList dst) (by simp [square])
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply length_encList_le_mul dst (by simp)
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  unfold Codec.cap
  split
  · assumption
  · rw [C.nat_eq]
    exact C.fits _ _

theorem tailSum_poly {v : Y → ℕ → K} (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (hv : ComputableInPolyTime (fun p => v p.1 p.2) (encProd input encUnary) dst) :
    ComputableInPolyTime (fun y => tailSum C (x y) (n y) (i y) (v y)) input dst := by
  apply C.sum_poly hx
  apply mapWithInput (range.comp hn)
  have par := fst input encUnary
  exact ite_decide (unary_lt' (hi.comp par) (snd input encUnary)) hv
    (C.nat_poly (hx.comp par) (const 0))

variable [Inhabited K]

theorem entry_poly (hs : ComputableInPolyTime s input (encList (encList dst)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun y => entry (s y) (i y) (j y)) input dst :=
  listGetDWithInput (listGetDWithInput hs hi []) hj default

theorem step_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hm : ComputableInPolyTime minus input dst)
    (ha : Efficient input dst a) (hs : ComputableInPolyTime s input (encList (encList dst))) :
    ComputableInPolyTime (fun y => step C (x y) (n y) (minus y) (a y) (s y))
      input (encList (encList dst)) := by
  apply square_poly C hx hn
  let pair := encProd (encProd input encUnary) encUnary
  have par := fst' (fst (encProd input encUnary) encUnary)
  have i := snd' (fst (encProd input encUnary) encUnary)
  have j := snd (encProd input encUnary) encUnary
  have ext := fst pair encUnary
  have k := snd pair encUnary
  have table := hs.comp (par.comp ext)
  have index := hx.comp par
  have diag := tailSum_poly C (v := fun (p : (Y × ℕ) × ℕ) k => entry (s p.1.1) k k) index
    (hn.comp par) i (entry_poly table k k)
  have off := C.mul_poly (index.comp ext) (entry_poly table (i.comp ext) k)
    (ha.get (par.comp ext) k (j.comp ext))
  exact C.add_poly index (C.mul_poly index (C.mul_poly index (hm.comp par) diag) ha)
    (tailSum_poly C (v := fun (p : (Y × ℕ) × ℕ) k =>
      C.mul (x p.1.1) (entry (s p.1.1) p.1.2 k) (a p.1.1 k p.2)) index (hn.comp par) i off)

theorem compute_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hm : ComputableInPolyTime minus input dst)
    (ha : Efficient input dst a) :
    ComputableInPolyTime (fun y => compute C (x y) (n y) (minus y) (a y)) input dst := by
  have count := unary_sub' hn (const 1)
  apply ite_decide (unary_beq hn (const 0)) (C.nat_poly hx (const 1))
  apply C.mul_poly hx (C.pow_poly hx hm count)
  apply entry_poly _ (const 0) (const 0)
  have par := fst input (encList (encList dst))
  have width := (C.width_time.comp hx).polyBounded
  have row := hn.polyBounded.mul (((PolyBounded.const 2).mul width).add (.const 1))
  have bound := hn.polyBounded.mul (((PolyBounded.const 2).mul row).add (.const 1))
  have matrix : Efficient (encProd input (encList (encList dst))) dst (fun p => a p.1) :=
    ha.get (fst' (fst' (fst _ encUnary))) (snd' (fst _ encUnary)) (snd _ encUnary)
  apply iterateWith (step := fun y => step C (x y) (n y) (minus y) (a y)) id' count
    (square_poly C hx hn ha) (step_poly C (hx.comp par) (hn.comp par) (hm.comp par) matrix
      (snd input (encList (encList dst)))) bound
  intro y k _
  cases k with
  | zero => exact square_bound C _ _ _
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact square_bound C _ _ _

end GraphCounting.Wilf.LocalDivision.Determinant
