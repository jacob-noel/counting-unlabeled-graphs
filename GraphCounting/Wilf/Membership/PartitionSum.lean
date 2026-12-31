module

public import GraphCounting.Wilf.Membership.PartitionTime

/-! # A uniform sum over all partitions

The verifier reads the multiplicity of each part and checks the total
size. Each partition has exactly one accepted description.
-/

@[expose] public section

namespace GraphCounting.Wilf.Membership.PartitionWord

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

def checked {B : Type} [Zero B] (f : ℕ × List ℕ → B) (x : ℕ × List Bool) : B :=
  if valid x.1 x.2 then f (x.1,pieces x.1 x.2) else 0

theorem checked_poly {B : Type} [Zero B] {out : B ↪ List Bool} {f : ℕ × List ℕ → B}
    (hf : ComputableInPolyTime f (encProd encUnary (encList encUnary)) out) :
    ComputableInPolyTime (checked f) (encProd encUnary encBits) out := by
  have n := fst encUnary encBits
  have w := snd encUnary encBits
  exact (valid_poly n w).ite (hf.comp (n.prod (pieces_poly n w))) (const 0)

theorem checked_sum {B : Type} [AddCommMonoid B] (f : ℕ × List ℕ → B) (n : ℕ)
    (F : Multiset ℕ → B)
    (hf : ∀ l : List ℕ, (l : Multiset ℕ) ∈ partitions n → f (n,l) = F l) :
    (∑ b : Fin (width n) → Bool, checked f (n,List.ofFn b)) = ∑ s ∈ partitions n, F s := by
  unfold checked
  dsimp only
  rw [← Finset.sum_filter]
  apply sum_bij (fun b _ => value n (List.ofFn b))
  · exact fun _ h => valid_iff.mp (mem_filter.mp h).2
  · intro a ha b hb eq
    apply (fields n).injective
    funext i
    apply Fin.ext
    rw [read_field (mem_filter.mp ha).2, read_field (mem_filter.mp hb).2, eq]
  · intro s hs
    have e := decode_encode s hs
    exact ⟨encode s hs, mem_filter.mpr ⟨mem_univ _,valid_iff.mpr (e.symm ▸ hs)⟩,e⟩
  · exact fun _ h => hf _ (valid_iff.mp (mem_filter.mp h).2)

theorem sum_mem {f : ℕ × List ℕ → ℕ}
    (hf : ComputableInPolyTime f (encProd encUnary (encList encUnary)) encNat)
    {F : ℕ → Multiset ℕ → ℕ}
    (spec : ∀ n (l : List ℕ), (l : Multiset ℕ) ∈ partitions n → f (n,l) = F n l) :
    (fun n => ∑ s ∈ partitions n, F n s) ∈ SharpP₁ := by
  have sum := SharpP.sum_bits_mem (mem_SharpP_of_polyTime (checked_poly hf)) width_poly
  simpa only [checked_sum f _ _ (spec _)] using sum

end GraphCounting.Wilf.Membership.PartitionWord
