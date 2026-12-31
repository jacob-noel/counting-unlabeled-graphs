module

public import GraphCounting.Wilf.LocalDivisionCodec
public import GraphCounting.Wilf.FourierCoordinates
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! # Lists of coefficients as canonical words

A residue is written as its least representative. A polynomial in a
monic quotient is written as a list of the coefficients of its remainder,
including all leading zeros up to the degree of the modulus.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Codec

open Turing.MultiTapeTM ComputableInPolyTime
open Fourier.Coordinates
variable {X Y K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {input : Y ↪ List Bool} {A : X → Type} [∀ x, CommRing (A x)]

def residues {L : X → ℕ} [∀ x, NeZero (L x)] (time : ComputableInPolyTime L src encNat) :
    Codec src (fun x => ZMod (L x)) encNat where
  encode x := ⟨ZMod.val, ZMod.val_injective _⟩
  width x := (L x).size
  fits x a := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (ZMod.val_lt a).le
  nat x m := m % L x
  add x a b := (a+b) % L x
  mul x a b := (a*b) % L x
  nat_eq x m := (ZMod.val_natCast _ _).symm
  add_eq x a b := (ZMod.val_add a b).symm
  mul_eq x a b := (ZMod.val_mul a b).symm
  width_time := binary_size.comp time
  nat_time := binary_mod' (snd _ _) (time.comp (fst _ _))
  add_time := binary_mod' (binary_add' (snd' (fst _ _)) (snd _ _)) (time.comp (fst' (fst _ _)))
  mul_time := binary_mod' (binary_mul' (snd' (fst _ _)) (snd _ _)) (time.comp (fst' (fst _ _)))

variable (C : Codec src A dst)

def total (x : X) (d : ℕ) (f : ℕ → K) := C.sum x ((List.range d).map f)

theorem total_eq (x : X) (d : ℕ) (f : ℕ → K) (a : ℕ → A x)
    (ok : ∀ i < d, f i = C.encode x (a i)) :
    C.total x d f = C.encode x (∑ i ∈ Finset.range d, a i) := by
  rw [total, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range, ← C.sum_eq,
    List.map_map]
  exact congrArg (C.sum x) (List.map_congr_left fun i hi => ok i (List.mem_range.mp hi))

theorem total_poly {x : Y → X} {d : Y → ℕ} {f : Y → ℕ → K}
    (hx : ComputableInPolyTime x input src) (hd : ComputableInPolyTime d input encUnary)
    (hf : ComputableInPolyTime (fun p => f p.1 p.2) (encProd input encUnary) dst) :
    ComputableInPolyTime (fun y => C.total (x y) (d y) (f y)) input dst :=
  C.sum_poly hx (mapWithInput (range.comp hd) hf)

/-- All data needed to implement an extension of the arithmetic. -/
structure Relation (p : ∀ x, Polynomial (A x)) (d : X → ℕ) where
  monic : ∀ x, (p x).Monic
  degree : ∀ x, (p x).degree = d x
  pos : ∀ x, 0 < d x
  size : ComputableInPolyTime d src encUnary
  reduce : X → ℕ → ℕ → K
  correct : ∀ x t i, i < d x →
    reduce x t i = C.encode x (entry (monic x) i (AdjoinRoot.root (p x) ^ t))
  time : ComputableInPolyTime (fun q => reduce q.1.1 q.1.2 q.2)
    (encProd (encProd src encUnary) encUnary) dst

namespace Relation

variable {C} {p : ∀ x, Polynomial (A x)} {d : X → ℕ} (R : C.Relation p d)
    {x : X}

def word (x : X) (a : AdjoinRoot (p x)) : List K :=
  (List.range (d x)).map fun i => C.encode x (entry (R.monic x) i a)

theorem read (a : AdjoinRoot (p x)) {i : ℕ} (hi : i < d x) (k : K) :
    (R.word x a).getD i k = C.encode x (entry (R.monic x) i a) := by
  rw [word, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem injective (x : X) : Function.Injective (R.word x) := by
  intro a b h
  apply Fourier.Coordinates.ext (R.monic x) (R.degree x).le
  intro i hi
  apply (C.encode x).injective
  rw [← R.read a hi (C.nat x 0), ← R.read b hi (C.nat x 0), h]

end Relation
end GraphCounting.Wilf.LocalDivision.Codec
