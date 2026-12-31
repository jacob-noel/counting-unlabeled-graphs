module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Defs

/-! # Uniform arithmetic for bounded coefficient rings

The dimension may change the coefficient ring. A single machine works
with ordinary words in K throughout. Its arithmetic only needs to agree
on the canonical representatives. The accumulator is capped after each
step so that even malformed lists give a polynomial running time.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision

open Turing.MultiTapeTM ComputableInPolyTime

/-- A uniform choice of representatives, their maximum bit length and
the three operations used by the cycle table. -/
structure Codec {X K : Type} (src : X ↪ List Bool)
    (A : X → Type) [∀ x, CommRing (A x)] (dst : K ↪ List Bool) where
  encode : ∀ x, A x ↪ K
  width : X → ℕ
  fits : ∀ x a, (dst (encode x a)).length ≤ width x
  nat : X → ℕ → K
  add : X → K → K → K
  mul : X → K → K → K
  nat_eq : ∀ x n, nat x n = encode x n
  add_eq : ∀ x a b, add x (encode x a) (encode x b) = encode x (a+b)
  mul_eq : ∀ x a b, mul x (encode x a) (encode x b) = encode x (a*b)
  width_time : ComputableInPolyTime width src encUnary
  nat_time : ComputableInPolyTime (fun p => nat p.1 p.2) (encProd src encNat) dst
  add_time : ComputableInPolyTime (fun p => add p.1.1 p.1.2 p.2)
    (encProd (encProd src dst) dst) dst
  mul_time : ComputableInPolyTime (fun p => mul p.1.1 p.1.2 p.2)
    (encProd (encProd src dst) dst) dst

namespace Codec

variable {X K Y : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst)
  {input : Y ↪ List Bool} {x : Y → X} {a b : Y → K} {l : Y → List K} {n : Y → ℕ}

theorem nat_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encNat) :
    ComputableInPolyTime (fun y => C.nat (x y) (n y)) input dst :=
  C.nat_time.comp (hx.prod hn)

theorem add_poly (hx : ComputableInPolyTime x input src) (ha : ComputableInPolyTime a input dst)
    (hb : ComputableInPolyTime b input dst) :
    ComputableInPolyTime (fun y => C.add (x y) (a y) (b y)) input dst :=
  C.add_time.comp ((hx.prod ha).prod hb)

theorem mul_poly (hx : ComputableInPolyTime x input src) (ha : ComputableInPolyTime a input dst)
    (hb : ComputableInPolyTime b input dst) :
    ComputableInPolyTime (fun y => C.mul (x y) (a y) (b y)) input dst :=
  C.mul_time.comp ((hx.prod ha).prod hb)

def cap (x : X) (a : K) :=
  if (dst a).length ≤ C.width x then a else C.nat x 0

theorem cap_poly (hx : ComputableInPolyTime x input src)
    (ha : ComputableInPolyTime a input dst) :
    ComputableInPolyTime (fun y => C.cap (x y) (a y)) input dst :=
  ite_decide (unary_le' ((encoding_length dst).comp ha) (C.width_time.comp hx))
    ha (C.nat_poly hx (const 0))

def reduce (op : X → K → K → K) (start : ℕ) (x : X) (l : List K) :=
  l.foldl (fun a b => C.cap x (op x a b)) (C.nat x start)

theorem reduce_bound (op : X → K → K → K) (start : ℕ) (x : X) (l : List K) :
    (dst (C.reduce op start x l)).length ≤ C.width x := by
  let step := fun x a b => C.cap x (op x a b)
  have bounded (k : K) (hk : (dst k).length ≤ C.width x) (v : List K) :
      (dst (v.foldl (step x) k)).length ≤ C.width x := by
    induction v generalizing k with
    | nil => exact hk
    | cons b v ih =>
      apply ih
      dsimp only [step,cap]
      split
      · assumption
      · rw [C.nat_eq]
        exact C.fits _ _
  apply bounded
  rw [C.nat_eq]
  exact C.fits _ _

private theorem reduce_poly {op : X → K → K → K}
    (hop : ComputableInPolyTime (fun p => op p.1.1 p.1.2 p.2)
      (encProd (encProd src dst) dst) dst) (start : ℕ)
    (hx : ComputableInPolyTime x input src) (hl : ComputableInPolyTime l input (encList dst)) :
    ComputableInPolyTime (fun y => C.reduce op start (x y) (l y)) input dst := by
  let step := fun x a b => C.cap x (op x a b)
  apply foldlWith (step := step) hx hl (C.nat_poly hx (const start))
    (C.cap_poly (fst' (fst _ dst)) hop) (C.width_time.comp hx).polyBounded
  intro y i _
  exact C.reduce_bound op start _ _

private theorem reduce_eq (x : X) {op : X → K → K → K} {f : A x → A x → A x}
    (hop : ∀ a b, op x (C.encode x a) (C.encode x b) = C.encode x (f a b))
    (start : ℕ) (v : List (A x)) :
    C.reduce op start x (v.map (C.encode x)) = C.encode x (v.foldl f start) := by
  unfold reduce
  rw [C.nat_eq]
  generalize (start : A x) = k
  induction v generalizing k with
  | nil => rfl
  | cons b v ih =>
    simp only [List.map_cons, List.foldl_cons, hop, cap, ite_eq_left (C.fits _ _)]
    exact ih _

def sum := C.reduce C.add 0
def prod := C.reduce C.mul 1

theorem sum_poly (hx : ComputableInPolyTime x input src)
    (hl : ComputableInPolyTime l input (encList dst)) :
    ComputableInPolyTime (fun y => C.sum (x y) (l y)) input dst :=
  C.reduce_poly C.add_time 0 hx hl

theorem prod_poly (hx : ComputableInPolyTime x input src)
    (hl : ComputableInPolyTime l input (encList dst)) :
    ComputableInPolyTime (fun y => C.prod (x y) (l y)) input dst :=
  C.reduce_poly C.mul_time 1 hx hl

theorem sum_eq (x : X) (v : List (A x)) :
    C.sum x (v.map (C.encode x)) = C.encode x v.sum := by
  rw [sum, C.reduce_eq x (C.add_eq x), Nat.cast_zero, List.sum_eq_foldl]

theorem prod_eq (x : X) (v : List (A x)) :
    C.prod x (v.map (C.encode x)) = C.encode x v.prod := by
  rw [prod, C.reduce_eq x (C.mul_eq x), Nat.cast_one, List.prod_eq_foldl]

def pow (x : X) (a : K) (n : ℕ) := C.prod x (List.replicate n a)

theorem pow_poly (hx : ComputableInPolyTime x input src) (ha : ComputableInPolyTime a input dst)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun y => C.pow (x y) (a y) (n y)) input dst :=
  C.prod_poly hx (ComputableInPolyTime.replicate hn ha)

theorem pow_eq (x : X) (a : A x) (n : ℕ) :
    C.pow x (C.encode x a) n = C.encode x (a^n) := by
  rw [pow, ← List.map_replicate, C.prod_eq, List.prod_replicate]

end Codec

end GraphCounting.Wilf.LocalDivision
