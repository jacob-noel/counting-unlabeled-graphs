module

public import GraphCounting.Complexity.Batch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Nonadaptive recovery of an ordered list of integers

The oracle still returns one binary integer per query. The decoder
returns the whole table in the prescribed order, including zero entries.
-/

@[expose] public section

namespace GraphCounting

open Turing.MultiTapeTM ComputableInPolyTime

/-- A batch with list output. The time bound on the decoder includes
writing every binary entry and framing the output list. -/
structure BatchList {X Y : Type} (src : X ↪ List Bool) (dst : Y ↪ List Bool)
    (f : X → List ℕ) (g : Y → ℕ) where
  queries : X → List Y
  width : X → ℕ
  decode : X × List ℕ → List ℕ
  queries_poly : ComputableInPolyTime queries src (encList dst)
  width_poly : ComputableInPolyTime width src encUnary
  decode_poly : ComputableInPolyTime decode (encProd src (encList encNat)) (encList encNat)
  size : ∀ x, ∀ y ∈ queries x, (g y).size ≤ width x
  correct : ∀ x, decode (x, (queries x).map g) = f x

variable {X I Y : Type} {src : X ↪ List Bool} {idx : I ↪ List Bool} {dst : Y ↪ List Bool}
    {F : I → ℕ} {g : Y → ℕ} {inputs : X → List I} {values : X → List ℕ}

/-- Flatten the requests in row order. The decoder splits the replies
at exactly the same boundaries, including empty blocks. -/
def Batch.rows (r : Batch idx dst F g)
    (hp : ComputableInPolyTime inputs src (encList idx)) :
    BatchList src dst (fun x => (inputs x).map F) g where
  queries x := (inputs x).flatMap r.queries
  width x := ((inputs x).map r.width).sum
  decode p := r.decodeMany (inputs p.1, p.2)
  queries_poly := by
    simpa only [Function.comp_def, List.flatMap_def] using
      (flatten _).comp ((map r.queries_poly).comp hp)
  width_poly := unary_sum.comp ((map r.width_poly).comp hp)
  decode_poly := r.decodeMany_poly.comp ((hp.comp (fst _ _)).prod (snd _ _))
  size := by
    intro x y hy
    obtain ⟨i, hi, hy⟩ := List.mem_flatMap.mp hy
    exact (r.size i y hy).trans (List.le_sum_of_mem (List.mem_map.mpr ⟨i, hi, rfl⟩))
  correct x := r.decodeMany_correct (inputs x)

/-- Summing the decoded entries preserves the query list and width. -/
def BatchList.sum (r : BatchList src dst values g) :
    Batch src dst (fun x => (values x).sum) g where
  queries := r.queries
  width := r.width
  decode p := (r.decode p).sum
  queries_poly := r.queries_poly
  width_poly := r.width_poly
  decode_poly := binary_sum.comp r.decode_poly
  size := r.size
  correct x := congrArg List.sum (r.correct x)

end GraphCounting
