module

public import GraphCounting.Wilf.DegreeBinomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-! # Bit cost of reading and ranking a fixed-weight word -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Binomial

open Turing.MultiTapeTM ComputableInPolyTime

abbrev pair := encProd encUnary encNat

theorem shorter (i : ℕ) (s : ℕ × ℕ) :
    (pair (step i s)).length ≤ (pair s).length := by
  unfold step
  split
  · simp only [pair,length_encProd,encUnary_apply,List.length_replicate,encNat_apply]
    have le := Nat.size_le_size (Nat.sub_le s.2 (i.choose s.1))
    simp only [Nat.size_eq_bits_len]
    omega
  · exact le_rfl

variable {X : Type} {src : X ↪ List Bool} {N m r i : X → ℕ}

theorem state_time (length : ComputableInPolyTime N src encUnary)
    (weight : ComputableInPolyTime m src encUnary) (index : ComputableInPolyTime r src encNat)
    (atPos : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => state (N x) (m x) (r x) (i x)) src pair := by
  have order := (listReverse encUnary).comp (range.comp length)
  have init := weight.prod index
  refine foldlWith (encA := encUnary) (step := fun x s t => if i x < t then step t s else s)
    id' order init ?_ init.polyBounded_length ?_
  · have xs := fst (encProd src pair) encUnary
    have s := xs.snd'
    have t := snd (encProd src pair) encUnary
    have cut := binary_choose' t s.fst'
    simpa only [step,decide_eq_true_eq,Function.comp_apply] using! (unary_lt' (atPos.comp xs.fst') t).ite
      ((binary_le' cut s.snd').ite ((unary_sub' s.fst' (const 1)).prod (binary_sub' s.snd' cut)) s) s
  · intro x j _
    have limit (l : List ℕ) (s : ℕ × ℕ) :
        (pair (l.foldl (fun s t => if i x < t then step t s else s) s)).length ≤ (pair s).length := by
      induction l generalizing s with
      | nil => exact le_rfl
      | cons t l ih =>
        rw [List.foldl_cons]
        exact (ih _).trans (by split; exact shorter _ _; exact le_rfl)
    exact limit _ _

theorem bit_time (length : ComputableInPolyTime N src encUnary)
    (weight : ComputableInPolyTime m src encUnary) (index : ComputableInPolyTime r src encNat)
    (atPos : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => bit (N x) (m x) (r x) (i x)) src encBool := by
  have s := state_time length weight index atPos
  exact binary_le' (binary_choose' atPos s.fst') s.snd'

open Finset

variable {f : X → ℕ → Bool}

theorem count_time (length : ComputableInPolyTime N src encUnary)
    (bits : ComputableInPolyTime (fun p => f p.1 p.2) (encProd src encUnary) encBool) :
    ComputableInPolyTime (fun x => count (N x) (f x)) src encUnary := by
  have each := bits.ite (const (encOut := encUnary) 1) (const 0)
  have total := unary_sum.comp (mapWithInput (f := fun x i => if f x i then 1 else 0)
    (range.comp length) each)
  convert total using 1
  funext x
  simp only [Function.comp_apply, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp [count]

theorem rank_time (length : ComputableInPolyTime N src encUnary)
    (bits : ComputableInPolyTime (fun p => f p.1 p.2) (encProd src encUnary) encBool) :
    ComputableInPolyTime (fun x => rank (N x) (f x)) src encNat := by
  have t := snd src encUnary
  have p := fst (encProd src encUnary) encUnary
  have selected := count_time (f := fun x : X × ℕ => f x.1) (unary_add' t (const 1))
    (bits.comp (p.fst'.prod (snd _ encUnary)))
  have term := bits.ite (binary_choose' t selected) (const 0)
  have total := binary_sum.comp (mapWithInput
    (f := fun x i => if f x i then i.choose (count (i+1) (f x)) else 0) (range.comp length) term)
  convert total using 1
  funext x
  simp only [rank,Function.comp_apply, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

end GraphCounting.Wilf.Degrees.Binomial
