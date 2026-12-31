module

public import GraphCounting.Wilf.UnaryPair
public import GraphCounting.TableHard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi

/-! # Packing the order and a fixed tuple into one unary index

The first coordinate is the ground-set size. Append each coordinate
of the data vector by the pairing of §1.2, in a fixed order independent
of the input. Unpacking follows these steps in reverse.
-/

@[expose] public section

namespace GraphCounting.Wilf.UnaryPair

open Finset Turing.MultiTapeTM ComputableInPolyTime

/-- Reindex the requests for a table by their unary pair code. -/
@[macro_inline] def batch {X : Type} {src : X ↪ List Bool} {f : X → ℕ} {g : ℕ × ℕ → ℕ}
    (r : Batch src (encProd encUnary encUnary) f g) : Batch src encUnary f (g ∘ unpack) where
  queries x := (r.queries x).map pack
  width := r.width
  decode := r.decode
  queries_poly := (map pack_poly).comp r.queries_poly
  width_poly := r.width_poly
  decode_poly := r.decode_poly
  size := by
    intro x y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    simpa only [Function.comp_apply,unpack_pack] using r.size x p hp
  correct x := by
    simp only [List.map_map,Function.comp_def,unpack_pack]
    exact r.correct x

theorem complete {g : ℕ → ℕ → ℕ}
    (mem : Function.uncurry g ∈ Cslib.Complexity.SharpP (encProd encUnary encUnary))
    (hard : TableHard g) : UnaryComplete (Function.uncurry g ∘ unpack) := by
  refine ⟨unary_count mem,fun f hf => ?_⟩
  obtain ⟨r⟩ := hard f hf
  exact ⟨batch r⟩

variable (ι : Type) [Fintype ι]

structure Tuple where
  code : ℕ × (ι → ℕ) ≃ ℕ
  write : ComputableInPolyTime code (encProd encUnary (encPi encUnary)) encUnary
  read : ComputableInPolyTime code.symm encUnary (encProd encUnary (encPi encUnary))

private theorem partial_tuple (s : Finset ι) :
    ∃ (put : ℕ × (ι → ℕ) → ℕ) (get : ℕ → ℕ × (ι → ℕ)),
      ComputableInPolyTime put (encProd encUnary (encPi encUnary)) encUnary ∧
      ComputableInPolyTime get encUnary (encProd encUnary (encPi encUnary)) ∧
      ∀ x n, put x = n ↔ (get n).1 = x.1 ∧ ∀ i ∈ s, (get n).2 i = x.2 i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Prod.fst,fun n => (n,fun _ => 0),fst _ _,id'.prod (const _),?_⟩
    simp [eq_comm]
  | @insert i s hi ih =>
    obtain ⟨put,get,write,read,spec⟩ := ih
    let add (x : ℕ × (ι → ℕ)) := pack (put x,x.2 i)
    let undo (n : ℕ) :=
      let prev := get (unpack n).1
      (prev.1,Function.update prev.2 i (unpack n).2)
    refine ⟨add,undo,?_,?_,?_⟩
    · exact pack_poly.comp (write.prod ((pi_apply encUnary i).comp (snd _ _)))
    · have prev := read.comp ((fst _ _).comp unpack_poly)
      exact ((fst _ _).comp prev).prod
        (pi_update ((snd _ _).comp prev) ((snd _ _).comp unpack_poly) i)
    · intro x n
      have paired : add x = n ↔ put x = (unpack n).1 ∧ x.2 i = (unpack n).2 := by
        rw [← Prod.mk.injEq, Prod.mk.eta]
        unfold add
        exact ⟨fun eq => by rw [← eq,unpack_pack],
          fun eq => by rw [eq,pack_unpack]⟩
      rw [paired,spec]
      simp only [undo,forall_mem_insert,Function.update_self]
      have away (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      constructor
      · rintro ⟨⟨base,old⟩,new⟩
        exact ⟨base,new.symm,fun j hj => by rw [Function.update_of_ne (away j hj),old j hj]⟩
      · rintro ⟨base,new,old⟩
        exact ⟨⟨base,fun j hj => by simpa [away j hj] using old j hj⟩,new.symm⟩

/-- One bijection fixed for all values of the order and the statistics. -/
theorem tuple : Nonempty (Tuple ι) := by
  obtain ⟨put,get,write,read,spec⟩ := partial_tuple ι univ
  have left (x) : get (put x) = x :=
    Prod.ext ((spec x _).mp rfl).1 (funext fun i => ((spec x _).mp rfl).2 i (mem_univ i))
  have right (n) : put (get n) = n := (spec _ _).mpr ⟨rfl,fun _ _ => rfl⟩
  exact ⟨⟨⟨put,get,left,right⟩,write,read⟩⟩

end GraphCounting.Wilf.UnaryPair
