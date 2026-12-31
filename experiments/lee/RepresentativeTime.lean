import BoardTime
import LeafBoard
import UnleafBoard

/-! # Computing the bounded-radius representative

The concrete list of roots and leaves is numbered by its positions.
The mathematical representative uses an arbitrary finite equivalence.
Canonization removes this choice before decoding.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open Turing.MultiTapeTM ComputableInPolyTime Placement
open GraphCounting.Wilf.Degrees.Reflection.Machine (Board board encBoard)
open scoped Classical

def recover (f : Board → Board) (n : ℕ) (B : Board) :=
  unleaf n (f (leafBoard n B))

theorem recover_eq {k n : ℕ} {f : Board → Board}
    (canon : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), (∀ v, H.degree v ≤ 3*k+3) →
      f (board H) = board (simpleForm (3*k+3) H))
    {G : SimpleGraph (Fin n)} (h : Within k G) :
    recover f n (board G) = board (representative k G) := by
  obtain ⟨m,H,eq,⟨e⟩⟩ := leafBoard_spec G
  have deg : ∀ v, H.degree v ≤ 3*k+3 := by
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [e.degree_eq]
    exact encode_bound h u
  have hd : 2 ≤ 3*k+3 := by omega
  obtain ⟨iso⟩ := simple_sound hd deg
  have count := nonleaves_card (e.trans iso)
  unfold recover representative
  rw [eq,canon H deg,unleaf_board _ count,
    decode_same hd deg (table_bound h) (e.symm.trans (number G))]

theorem recover_time {X : Type} {src : X ↪ List Bool} {f : Board → Board}
    {n : X → ℕ} {B : X → Board}
    (hf : ComputableInPolyTime f encBoard encBoard)
    (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => recover f (n x) (B x)) src encBoard :=
  unleaf_time hn (hf.comp (leafBoard_time hn hB))

end GraphCounting.Wilf.Degrees.Bounded.Machine

#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.recover_eq
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.recover_time
