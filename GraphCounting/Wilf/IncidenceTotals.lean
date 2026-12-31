module

public import GraphCounting.Wilf.SupportRecipe

/-! # A fixed sum of incidence statistics

To count the marked sides of the square we read four populations and
put one constraint on their sum. In §6 this sum is four times the side length.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support.Recipe

open Finset PrimeSearch Turing.MultiTapeTM ComputableInPolyTime

variable {A : Fin 4 → Type} [∀ j, Fintype (A j)] (r : Recipe A)
  {ι : Type} [Fintype ι] (extra : ι → Statistic (tier A)) {target : ℕ → ℕ}

def checkTotal (target : ℕ → ℕ) (n : ℕ) (v : r.Index ⊕ ι → ℕ) : Bool :=
  r.check n (fun i => v (.inl i)) && ((∑ i, v (.inr i)) == target n)

theorem checkTotal_poly (ht : ComputableInPolyTime target encUnary encUnary) :
    ComputableInPolyTime (Function.uncurry (r.checkTotal (ι := ι) target))
      (encProd encUnary (encPi encUnary)) encBool := by
  let vec := encPi (Index := r.Index ⊕ ι) encUnary
  have input := fst encUnary vec
  have values := snd encUnary vec
  have old : ComputableInPolyTime
      (fun p : ℕ × (r.Index ⊕ ι → ℕ) => fun i : r.Index => p.2 (.inl i))
      (encProd encUnary vec) (encPi encUnary) :=
    ComputableInPolyTime.pi (fun i => (pi_apply _ _).comp values)
  have total := Markers.sum_poly univ
    (a := fun p : ℕ × (r.Index ⊕ ι → ℕ) => fun i : ι => p.2 (.inr i))
    (fun _ => (pi_apply _ _).comp values)
  exact bool_and' (r.check_poly.comp (input.prod old)) (unary_beq total (ht.comp input))

end GraphCounting.Wilf.Support.Recipe
