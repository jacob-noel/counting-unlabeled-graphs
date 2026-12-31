module

public import GraphCounting.Wilf.CoefficientWords

/-! # Polynomial bit cost of reducing products in a monic quotient -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Codec.Relation

open Turing.MultiTapeTM ComputableInPolyTime
open Fourier.Coordinates

variable {X K : Type} [Inhabited K] {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] {C : Codec src A dst}
  {p : ∀ x, Polynomial (A x)} {d : X → ℕ} (R : C.Relation p d)

def multiply (x : X) (a b : List K) :=
  (List.range (d x)).map fun k =>
    C.total x (d x) fun i =>
      C.total x (d x) fun j =>
        C.mul x (C.mul x (a.getD i default) (b.getD j default)) (R.reduce x (i+j) k)

theorem multiply_eq (x : X) (a b : AdjoinRoot (p x)) :
    R.multiply x (R.word x a) (R.word x b) = R.word x (a*b) := by
  apply List.map_congr_left
  intro k hk
  rw [convolution (R.monic x) (R.degree x).le]
  apply C.total_eq
  intro i hi
  apply C.total_eq
  intro j hj
  rw [R.read a hi, R.read b hj, R.correct x _ k (List.mem_range.mp hk), C.mul_eq, C.mul_eq]

theorem multiply_time :
    ComputableInPolyTime (fun q => R.multiply q.1.1 q.1.2 q.2)
      (encProd (encProd src (encList dst)) (encList dst)) (encList dst) := by
  let E := encProd (encProd src (encList dst)) (encList dst)
  have x := fst' (fst (encProd src (encList dst)) (encList dst))
  have a := snd' (fst (encProd src (encList dst)) (encList dst))
  have b := snd (encProd src (encList dst)) (encList dst)
  apply mapWithInput (range.comp (R.size.comp x))
  have xk := x.comp (fst E encUnary)
  apply C.total_poly xk (R.size.comp xk)
  have xi := xk.comp (fst _ encUnary)
  apply C.total_poly xi (R.size.comp xi)
  have xj := xi.comp (fst _ encUnary)
  have row := fst' (fst' (fst (encProd (encProd E encUnary) encUnary) encUnary))
  have k := snd' (fst' (fst (encProd (encProd E encUnary) encUnary) encUnary))
  have i := snd' (fst (encProd (encProd E encUnary) encUnary) encUnary)
  have j := snd (encProd (encProd E encUnary) encUnary) encUnary
  exact C.mul_poly xj (C.mul_poly xj (listGetDWithInput (a.comp row) i default)
    (listGetDWithInput (b.comp row) j default))
    (R.time.comp ((xj.prod (unary_add' i j)).prod k))

def extend : Codec src (fun x => AdjoinRoot (p x)) (encList dst) where
  encode x := ⟨R.word x, R.injective x⟩
  width x := d x * (2*C.width x+1)
  fits x a := by
    apply length_encList_le_mul dst (by simp [word])
    intro k hk
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hk
    exact C.fits _ _
  nat x m := (List.range (d x)).map fun i => C.nat x (if i = 0 then m else 0)
  add x a b := (List.range (d x)).map fun i => C.add x (a.getD i default) (b.getD i default)
  mul := R.multiply
  nat_eq x m := by
    change _ = R.word x m
    have pos : 0 < (p x).degree := by rw [R.degree]; exact Nat.cast_pos.mpr (R.pos x)
    exact List.map_congr_left fun i _ => by
      by_cases h : i = 0 <;> simp only [C.nat_eq, Fourier.Coordinates.nat (R.monic x) pos,
        h, ite_true, ite_false, Nat.cast_zero]
  add_eq x a b := by
    change (List.range (d x)).map (fun i => C.add x ((R.word x a).getD i default)
      ((R.word x b).getD i default)) = R.word x (a+b)
    refine List.map_congr_left fun i hi => ?_
    rw [R.read a (List.mem_range.mp hi), R.read b (List.mem_range.mp hi), C.add_eq,
      map_add (entry (R.monic x) i)]
  mul_eq := R.multiply_eq
  width_time := unary_mul' R.size (unary_add' (unary_mul' (const 2) C.width_time) (const 1))
  nat_time := by
    apply mapWithInput (range.comp (R.size.comp (fst _ _)))
    have u := fst (encProd src encNat) encUnary
    exact C.nat_poly u.fst' (ite_decide (unary_beq (snd _ _) (const 0)) u.snd' (const 0))
  add_time := by
    apply mapWithInput (range.comp (R.size.comp (fst' (fst _ _))))
    have u := fst (encProd (encProd src (encList dst)) (encList dst)) encUnary
    have i := snd (encProd (encProd src (encList dst)) (encList dst)) encUnary
    exact C.add_poly u.fst'.fst' (listGetDWithInput u.fst'.snd' i default)
      (listGetDWithInput u.snd' i default)
  mul_time := R.multiply_time

/-- Canonical list for a power of the generator. -/
def generator (x : X) (t : ℕ) := (List.range (d x)).map (R.reduce x t)

theorem generator_eq (x : X) (t : ℕ) :
    R.generator x t = R.extend.encode x (AdjoinRoot.root (p x) ^ t) := by
  exact List.map_congr_left fun i hi => R.correct x t i (List.mem_range.mp hi)

omit [Inhabited K] in
theorem generator_poly :
    ComputableInPolyTime (fun q => R.generator q.1 q.2)
      (encProd src encUnary) (encList dst) :=
  mapWithInput (range.comp (R.size.comp (fst _ _))) R.time

def constant (_ : C.Relation p d) (x : X) (a : K) :=
  (List.range (d x)).map fun i => if i = 0 then a else C.nat x 0

theorem constant_eq (x : X) (a : A x) :
    R.constant x (C.encode x a) = R.extend.encode x (AdjoinRoot.of _ a) := by
  have one : AdjoinRoot.of (p x) a = a • (1 : AdjoinRoot (p x)) := by
    rw [Algebra.smul_def, mul_one]
    rfl
  have pos : 0 < (p x).degree := (R.degree x).symm ▸ Nat.cast_pos.mpr (R.pos x)
  change _ = R.word x _
  rw [one]
  refine List.map_congr_left fun i _ => ?_
  have e := power (R.monic x) (t := 0) (by simpa using pos) i
  rw [pow_zero] at e
  rw [map_smul, e]
  by_cases hi : i = 0 <;> simp [C.nat_eq, hi, Ne.symm]

omit [Inhabited K] in
theorem constant_poly :
    ComputableInPolyTime (fun q => R.constant q.1 q.2) (encProd src dst) (encList dst) := by
  apply mapWithInput (range.comp (R.size.comp (fst _ _)))
  exact ite_decide (unary_beq (snd _ _) (const 0)) (snd' (fst _ _))
    (C.nat_poly (fst' (fst _ _)) (const 0))

end GraphCounting.Wilf.LocalDivision.Codec.Relation
