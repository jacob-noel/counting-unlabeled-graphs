module

public import GraphCounting.Wilf.DegreeNormalize
public import GraphCounting.Wilf.DegreeReflectionTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Choosing the last degree in §12

Use the common degree whenever the degree sum is even. Otherwise
the order is odd, so the final degree must be even. If the scan
finds none, its sentinel certifies a zero count by the parity test.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open Turing.MultiTapeTM ComputableInPolyTime

def lastChoice (bits : List Bool) (k : ℕ) : ℕ :=
  if bits.length * k % 2 = 0 then k
  else Reflection.first bits.length fun i => bits[i]? = some true ∧ i % 2 = 0

private theorem first_missing {n : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (missing : ¬ ∃ i < n, p i) : Reflection.first n p = n := by
  have empty : ((List.range n).filter fun i => decide (p i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i h
    obtain ⟨hi,test⟩ := List.mem_filter.mp h
    exact missing ⟨i,List.mem_range.mp hi,of_decide_eq_true test⟩
  rw [Reflection.first,empty]
  rfl

theorem lastChoice_spec (bits : List Bool) {k : ℕ} (hk : k ∈ allowedSet bits) :
    (lastChoice bits k = bits.length ∧ count bits.length (· ∈ allowedSet bits) = 0) ∨
      (lastChoice bits k ∈ allowedSet bits ∧ Even ((bits.length-1)*k + lastChoice bits k)) := by
  have lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  unfold lastChoice
  split
  next even =>
    refine Or.inr ⟨hk,?_⟩
    rw [← Nat.succ_mul,show (bits.length-1).succ = bits.length by omega,Nat.even_iff]
    exact even
  next odd =>
    have oddOrder : ¬ Even bits.length :=
      fun h => odd (Nat.even_iff.mp (h.mul_right k))
    by_cases ex : ∃ i < bits.length, bits[i]? = some true ∧ i % 2 = 0
    · obtain ⟨hi,⟨allowed,even⟩,_⟩ := Reflection.first_spec ex
      have prev : Even (bits.length-1) := by rw [Nat.even_iff] at oddOrder ⊢; omega
      exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,allowed⟩,
        (prev.mul_right k).add (Nat.even_iff.mpr even)⟩
    · refine Or.inl ⟨first_missing ex,parity_zero oddOrder ?_⟩
      intro i hi even
      obtain ⟨lt,yes⟩ := Finset.mem_filter.mp hi
      exact ex ⟨i,Finset.mem_range.mp lt,yes,Nat.even_iff.mp even⟩

theorem lastChoice_time {X : Type} {src : X ↪ List Bool} {b : X → List Bool} {k : X → ℕ}
    (hb : ComputableInPolyTime b src encBits) (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => lastChoice (b x) (k x)) src encUnary := by
  have len := length_bits.comp hb
  apply ite_decide (unary_beq (unary_mod' (unary_mul' len hk) (const 2)) (const 0)) hk
  apply Reflection.Machine.first_time len
  have i := snd src encUnary
  have bit := bitsGetElem? (hb.comp (fst src encUnary)) i
  exact decide_and (decide_eq' bit (const (some true))) (unary_beq (unary_mod' i (const 2)) (const 0))

end GraphCounting.Wilf.Degrees
