module

public import GraphCounting.Wilf.DegreeScalar
public import GraphCounting.Wilf.DegreeWeightedGrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Computing a sum of cost coefficients

One loop over the factorial grid evaluates the weighted product
at each point. The inner test sums the inverse powers indexed by
the allowed costs. We keep the whole scalar until after averaging.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine Finset
open Turing.MultiTapeTM ComputableInPolyTime

def costTest (m L j : ℕ) :=
  let h := Fourier.Machine.H m
  baseCodec.total m (min (L+1) h) fun d => scalarPoint m (j * (h - d % h))

def costAverage (m L : ℕ) (f : List ℕ → List ℕ) :=
  baseCodec.mul m (scalarNormal m) (baseCodec.total m (Fourier.Machine.H m) fun j =>
    baseCodec.mul m (costTest m L j) (f (scalarPoint m j)))

theorem costTest_eq (m L j : ℕ) :
    costTest m L j = baseCodec.encode m
      ((scalarGrid m).test (range (min (L+1) (Fourier.Machine.H m))) j) := by
  apply baseCodec.total_eq
  intro d _
  rw [scalarPoint_eq,Nat.cast_mul,Nat.cast_sub (Nat.mod_lt _ (grid_prime m).out.pos).le,
    ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

theorem gridTotal_eq (m : ℕ) (f : ℕ → List ℕ) (F : ZMod (Fourier.Machine.H m) → Scalar m)
    (ok : ∀ j : ℕ, f j = baseCodec.encode m (F j)) :
    baseCodec.total m (Fourier.Machine.H m) f = baseCodec.encode m (∑ j, F j) := by
  rw [baseCodec.total_eq m _ _ (fun j => F j) (fun j _ => ok j)]
  apply congrArg (baseCodec.encode m)
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (index m) _ _ (fun j => (congrArg F (index_cast m j)).symm)

theorem costAverage_eq (m L : ℕ) (f : List ℕ → List ℕ) (F : Scalar m → Scalar m)
    (ok : ∀ t, f (baseCodec.encode m t) = baseCodec.encode m (F t)) :
    costAverage m L f = baseCodec.encode m (costMean (scalarGrid m) L F) := by
  rw [costAverage,scalarNormal_eq,costMean,Fourier.Grid.mean,← baseCodec.mul_eq]
  apply congrArg (baseCodec.mul m _)
  apply gridTotal_eq
  intro j
  rw [costTest_eq,scalarPoint_eq,ok,baseCodec.mul_eq]

variable {X : Type} {src : X ↪ List Bool} {m L j : X → ℕ} {f : X → List ℕ → List ℕ}

theorem costTest_time (hm : ComputableInPolyTime m src encUnary)
    (hL : ComputableInPolyTime L src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => costTest (m x) (L x) (j x)) src (encList encNat) := by
  have grid := grid_time.comp hm
  apply baseCodec.total_poly hm (unary_min.comp ((unary_add' hL (const 1)).prod grid))
  have x := fst src encUnary
  have h := grid.comp x
  exact scalarPoint_time (hm.comp x)
    (unary_mul' (hj.comp x) (unary_sub' h (unary_mod' (snd src encUnary) h)))

theorem costAverage_time (hm : ComputableInPolyTime m src encUnary)
    (hL : ComputableInPolyTime L src encUnary)
    (hf : ComputableInPolyTime (fun p : X × List ℕ => f p.1 p.2)
      (encProd src (encList encNat)) (encList encNat)) :
    ComputableInPolyTime (fun x => costAverage (m x) (L x) (f x)) src (encList encNat) := by
  have x := fst src encUnary
  have j := snd src encUnary
  have test := costTest_time (hm.comp x) (hL.comp x) j
  have arg := scalarPoint_time (hm.comp x) j
  exact baseCodec.mul_poly hm (scalarNormal_time hm) (baseCodec.total_poly hm (grid_time.comp hm)
    (baseCodec.mul_poly (hm.comp x) test (hf.comp (x.prod arg))))

end GraphCounting.Wilf.Degrees.Reserve.Machine
