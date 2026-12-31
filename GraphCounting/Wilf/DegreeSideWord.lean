module

public import GraphCounting.Wilf.DegreeReserveGuard
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Checking the side bits of a permutation

One step around every cycle suffices to test a proposed word.
The accepted words are exactly the side assignments used in the table.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def sidesValid (n : ℕ) (images : List ℕ) (bits : List Bool) : Bool :=
  decide (bits.length = n) &&
    decide ((List.range n).map (fun i => bits.getD (images.getD i 0) false) = bits)

theorem sidesValid_time {X : Type} {src : X ↪ List Bool}
    {n : X → ℕ} {images : X → List ℕ} {bits : X → List Bool}
    (hn : ComputableInPolyTime n src encUnary)
    (hi : ComputableInPolyTime images src (encList encUnary))
    (hb : ComputableInPolyTime bits src encBits) :
    ComputableInPolyTime (fun x => sidesValid (n x) (images x) (bits x)) src encBool := by
  have w := bitsToList.comp hb
  refine bool_and' (decide_eq' w.length_list' hn) (decide_eq' ?_ w)
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  exact listGetDWithInput (w.comp p) (listGetDWithInput (hi.comp p) (snd _ encUnary) 0) false

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

private theorem get_image (i : Fin n) :
    (List.ofFn (fun j : Fin n => (σ j).val)).getD i.val 0 = (σ i).val := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

private theorem on_cycles (f : Fin n → Bool) (step : ∀ i, f (σ i) = f i) (i : Fin n) :
    f (classOf σ i).out = f i := by
  have fixed (j : ℕ) (x : Fin n) : f ((σ^j) x) = f x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,step,ih]
  obtain ⟨j,_,hj⟩ := phase_exists (classOf σ i) i rfl
  exact (fixed j _).symm.trans (congrArg f hj)

theorem sidesValid_iff (bits : List Bool) :
    sidesValid n (List.ofFn fun i => (σ i).val) bits = true ↔
      ∃ side : Cycles σ → Bool, Table.cycleWord σ side = bits := by
  simp only [sidesValid,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨len,eq⟩
    let f := fun i : Fin n => bits.getD i.val false
    have step (i : Fin n) : f (σ i) = f i := by
      have at_i := congrArg (fun L : List Bool => L.getD i.val false) eq
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map,List.length_range]; exact i.isLt),
        List.getElem_map,List.getElem_range,get_image] at at_i
      exact at_i
    refine ⟨fun c => f c.out,?_⟩
    unfold Table.cycleWord
    apply List.ext_getElem
    · rw [List.length_ofFn,len]
    intro i hi hj
    rw [List.getElem_ofFn,Function.comp_apply,on_cycles σ f step]
    exact List.getD_eq_getElem _ false hj
  · rintro ⟨side,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    apply Reflection.Machine.range_map
    intro i
    rw [get_image,Table.cycleWord,List.getD_eq_getElem _ _
      (by rw [List.length_ofFn]; exact (σ i).isLt),List.getElem_ofFn]
    simp

end GraphCounting.Wilf.Degrees.Reserve.Machine
