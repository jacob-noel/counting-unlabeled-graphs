module

public import GraphCounting.Wilf.DegreeNormalize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! # Choosing the orientation of a degree mask

An allowed degree attaining the radius is either k or n−1−k.
Keep the mask if it allows k. Otherwise reverse it, which corresponds
to complementing every graph.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open Finset Insertion.Upper
open Turing.MultiTapeTM ComputableInPolyTime

def orient (bits : List Bool) (k : ℕ) : List Bool :=
  if bits.getD k false then bits else bits.reverse

theorem orient_length (bits : List Bool) (k : ℕ) :
    (orient bits k).length = bits.length := by
  unfold orient
  split <;> simp

theorem allowedSet_reverse (bits : List Bool) :
    allowedSet bits.reverse = reflect bits.length (allowedSet bits) := by
  apply Finset.ext
  intro d
  simp only [allowedSet,reflect,mem_image,mem_filter,mem_range,List.length_reverse]
  constructor
  · rintro ⟨hd,bit⟩
    rw [List.getElem?_reverse hd] at bit
    exact ⟨_,⟨by omega,bit⟩,by omega⟩
  · rintro ⟨u,⟨hu,bit⟩,rfl⟩
    have hd : bits.length-1-u < bits.length := by omega
    rw [List.getElem?_reverse hd,Nat.sub_sub_self (by omega : u ≤ bits.length-1)]
    exact ⟨hd,bit⟩

private theorem bit_allowed (bits : List Bool) (k : ℕ) :
    bits.getD k false = true ↔ k ∈ allowedSet bits := by
  by_cases lt : k < bits.length
  · simp [allowedSet,lt]
  · simp [allowedSet,lt,List.getD_eq_getElem?_getD]

/-- The specific mask returned by the algorithm satisfies all four
conclusions of the normalization argument. -/
theorem orient_spec (bits : List Bool) (hk : 0 < radius bits.length (allowedSet bits)) :
    let k := radius bits.length (allowedSet bits)
    let A := allowedSet (orient bits k)
    (∀ d ∈ A, d < bits.length) ∧ k ∈ A ∧
      (∀ d ∈ A, min d (bits.length-1-d) ≤ k) ∧
      count bits.length (· ∈ A) = count bits.length (· ∈ allowedSet bits) := by
  intro k A
  have hs : ∀ d ∈ allowedSet bits, d < bits.length :=
    fun _ h => mem_range.mp (mem_filter.mp h).1
  unfold A orient
  split
  · rename_i bit
    exact ⟨hs,(bit_allowed bits k).mp bit,radius_bound _ _,rfl⟩
  rename_i bit
  rw [allowedSet_reverse]
  refine ⟨reflect_lt hs,?_,?_,(count_reflect hs).symm⟩
  · have ne : (allowedSet bits).Nonempty := by
      by_contra! empty
      simp [empty,radius] at hk
    obtain ⟨d,hd,e⟩ := exists_mem_eq_sup (allowedSet bits) ne
      (fun d => min d (bits.length-1-d))
    change k = min d (bits.length-1-d) at e
    have high : bits.length-1-d ≤ d := by
      by_contra! low
      have eq := e.trans (min_eq_left low.le)
      exact bit ((bit_allowed bits k).mpr (eq.symm ▸ hd))
    rw [e,min_eq_right high]
    exact mem_image_of_mem _ hd
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    rw [Nat.sub_sub_self (show u ≤ bits.length-1 by have := hs u hu; omega),min_comm]
    exact radius_bound _ _ _ hu

theorem orient_time {X : Type} {src : X ↪ List Bool} {b : X → List Bool} {k : X → ℕ}
    (hb : ComputableInPolyTime b src encBits) (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => orient (b x) (k x)) src encBits :=
  (bitsGetDWithInput hb hk false).ite hb (bitsReverse.comp hb)

end GraphCounting.Wilf.Degrees
