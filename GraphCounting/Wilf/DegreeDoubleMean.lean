module

public import GraphCounting.Wilf.DegreeDoubleGrid
public import GraphCounting.Wilf.FourierFactors
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Computing the Laurent cost window on two copies of the grid

The outer loops evaluate the marked determinant at a pair of grid
points. The weight at those points tests the two nonnegative indices
against the cost interval. Throughout the calculation a coefficient
is a full truncated series in z.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Insertion.Cost Finset
open Turing.MultiTapeTM ComputableInPolyTime

def inversePower (m i p : ℕ) := point m (i * (H m - p % H m))

def lowerTest (m η L j p : ℕ) :=
  codec.total m (H m) fun q =>
    if decide (q ≤ η + p) && decide (η + p ≤ q + L) then inversePower m j q
    else codec.nat m 0

def windowTest (m η L i j : ℕ) :=
  codec.total m (H m) fun p => codec.mul m (inversePower m i p) (lowerTest m η L j p)

def mean (m : ℕ) (f : ℕ → Word) :=
  codec.mul m (normal m) (codec.total m (H m) f)

def windowMean (m η L : ℕ) (f : Word → Word → Word) :=
  mean m fun i => mean m fun j =>
    codec.mul m (windowTest m η L i j) (f (point m i) (point m j))

theorem inversePower_eq (m i p : ℕ) :
    inversePower m i p = enc m ((g m).point (i * -(p : ZMod (H m)))) := by
  rw [inversePower,point_eq,Nat.cast_mul,Nat.cast_sub (Nat.mod_lt _ (grid_prime m).out.pos).le,
    ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

theorem lowerTest_eq (m η L j p : ℕ) :
    lowerTest m η L j p = enc m ((g m).test
      ((range (H m)).filter fun q => q ≤ η+p ∧ η+p ≤ q+L) j) := by
  rw [lowerTest,Grid.test,sum_filter]
  apply codec.total_eq
  intro q _
  simp only [Bool.and_eq_true,decide_eq_true_eq,inversePower_eq,codec.nat_eq,Nat.cast_zero]
  split <;> rfl

theorem windowTest_eq (m η L i j : ℕ) :
    windowTest m η L i j = enc m (doubleTest (g m) η L i j) := by
  apply codec.total_eq
  intro p _
  rw [lowerTest_eq,inversePower_eq,codec.mul_eq]
  simp only [Grid.test,sum_singleton]

theorem mean_eq (m : ℕ) (f : ℕ → Word) (F : ZMod (H m) → Value m)
    (ok : ∀ j : ℕ, f j = enc m (F j)) :
    mean m f = enc m ((g m).mean F) := by
  rw [mean,normal_eq,Grid.mean,codec.total_eq m _ _ (fun j => F j) (fun j _ => ok j),
    codec.mul_eq,← Fin.sum_univ_eq_sum_range]
  apply congrArg (fun a => enc m ((g m).normal * a))
  symm
  exact Fintype.sum_equiv (index m) _ _ (fun j => (congrArg F (index_cast m j)).symm)

theorem windowMean_eq (m η L : ℕ) (f : Word → Word → Word) (F : Value m → Value m → Value m)
    (ok : ∀ u v, f (enc m u) (enc m v) = enc m (F u v)) :
    windowMean m η L f = enc m (doubleMean (g m) η L F) := by
  apply mean_eq
  intro i
  apply mean_eq
  intro j
  rw [windowTest_eq,point_eq,point_eq,ok,codec.mul_eq]

variable {X : Type} {src : X ↪ List Bool} {m η L i j p : X → ℕ}

theorem inversePower_time (hm : ComputableInPolyTime m src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hp : ComputableInPolyTime p src encUnary) :
    ComputableInPolyTime (fun x => inversePower (m x) (i x) (p x)) src encWord :=
  have h := grid_time.comp hm
  point_time hm (unary_mul' hi (unary_sub' h (unary_mod' hp h)))

theorem lowerTest_time (hm : ComputableInPolyTime m src encUnary)
    (hη : ComputableInPolyTime η src encUnary) (hL : ComputableInPolyTime L src encUnary)
    (hj : ComputableInPolyTime j src encUnary) (hp : ComputableInPolyTime p src encUnary) :
    ComputableInPolyTime (fun x => lowerTest (m x) (η x) (L x) (j x) (p x)) src encWord := by
  apply codec.total_poly hm (grid_time.comp hm)
  have x := fst src encUnary
  have q := snd src encUnary
  have a := (unary_add' hη hp).comp x
  exact (bool_and' (unary_le' q a) (unary_le' a (unary_add' q (hL.comp x)))).ite
    (inversePower_time (hm.comp x) (hj.comp x) q) (codec.nat_poly (hm.comp x) (const 0))

theorem windowTest_time (hm : ComputableInPolyTime m src encUnary)
    (hη : ComputableInPolyTime η src encUnary) (hL : ComputableInPolyTime L src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => windowTest (m x) (η x) (L x) (i x) (j x)) src encWord := by
  apply codec.total_poly hm (grid_time.comp hm)
  have x := fst src encUnary
  have p := snd src encUnary
  exact codec.mul_poly (hm.comp x) (inversePower_time (hm.comp x) (hi.comp x) p)
    (lowerTest_time (hm.comp x) (hη.comp x) (hL.comp x) (hj.comp x) p)

theorem mean_time {f : X → ℕ → Word} (hm : ComputableInPolyTime m src encUnary)
    (hf : ComputableInPolyTime (fun y : X × ℕ => f y.1 y.2) (encProd src encUnary) encWord) :
    ComputableInPolyTime (fun x => mean (m x) (f x)) src encWord :=
  codec.mul_poly hm (normal_time.comp hm) (codec.total_poly hm (grid_time.comp hm) hf)

theorem windowMean_time {f : X → Word → Word → Word}
    (hm : ComputableInPolyTime m src encUnary)
    (hη : ComputableInPolyTime η src encUnary) (hL : ComputableInPolyTime L src encUnary)
    (hf : ComputableInPolyTime (fun y : X × Word × Word => f y.1 y.2.1 y.2.2)
      (encProd src (encProd encWord encWord)) encWord) :
    ComputableInPolyTime (fun x => windowMean (m x) (η x) (L x) (f x)) src encWord := by
  apply mean_time hm
  have xi := fst (encProd src encUnary) encUnary
  have x := xi.fst'
  have i := xi.snd'
  have j := snd (encProd src encUnary) encUnary
  have n := hm.comp x
  exact mean_time (hm.comp (fst src encUnary)) (codec.mul_poly n
    (windowTest_time n (hη.comp x) (hL.comp x) i j)
    (hf.comp (x.prod ((point_time n i).prod (point_time n j)))))

end GraphCounting.Wilf.Fourier.Machine
