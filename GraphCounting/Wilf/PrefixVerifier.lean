module

public import GraphCounting.Wilf.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic.GCongr

/-! # A verifier for the two initial prefixes of §6.4

The library verifier expects a framed pair. We may enlarge its witness
length b(n) by n, requiring all the new bits to be zero. The new length is
strictly increasing, so the verifier can reconstruct the pair from the
witness track alone. This leaves the unary track read-only and permits
the binary single-tape simulation without changing the count.
-/

@[expose] public section

namespace GraphCounting.Wilf.Prefix

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def width (p : Polynomial ℕ) (n : ℕ) := p.eval n + n

theorem width_strict (p : Polynomial ℕ) : StrictMono (width p) := by
  intro i j hij
  apply Nat.add_lt_add_of_le_of_lt _ hij
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hij.le _)

def readOrder (p : Polynomial ℕ) (l : ℕ) :=
  Nat.findGreatest (fun n => width p n ≤ l) l

theorem readOrder_width (p : Polynomial ℕ) (n : ℕ) : readOrder p (width p n) = n := by
  have fits : n ≤ width p n := Nat.le_add_left _ _
  apply Nat.le_antisymm
  · apply (width_strict p).le_iff_le.mp
    exact Nat.findGreatest_spec (P := fun i => width p i ≤ width p n) fits le_rfl
  · exact Nat.le_findGreatest fits le_rfl

def verify (p : Polynomial ℕ) (V : ℕ × List Bool → Bool) (w : List Bool) : Bool :=
  let n := readOrder p w.length
  decide (w.drop (p.eval n) = List.replicate n false) && V (n, w.take (p.eval n))

theorem width_poly (p : Polynomial ℕ) :
    ComputableInPolyTime (width p) encUnary encUnary :=
  unary_add' (unary_eval p) id'

theorem readOrder_poly (p : Polynomial ℕ) :
    ComputableInPolyTime (readOrder p) encUnary encUnary := by
  unfold readOrder
  apply ComputableInPolyTime.findGreatest id'
  exact unary_le' ((width_poly p).comp (snd _ _)) (fst _ _)

theorem verify_poly (p : Polynomial ℕ) {V : ℕ × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (verify p V) encBits encBool := by
  have n := (readOrder_poly p).comp length_bits
  have size := (unary_eval p).comp n
  have pad := decide_eq' (bitsDropWithInput id' size) ((bitsReplicate false).comp n)
  exact bool_and' pad (hV.comp (n.prod (bitsTakeWithInput id' size)))

def vector {l : ℕ} (w : List Bool) (len : w.length = l) : Fin l → Bool :=
  fun i => w.get ⟨i.val, by rw [len]; exact i.isLt⟩

theorem ofFn_vector {l : ℕ} (w : List Bool) (len : w.length = l) :
    List.ofFn (vector w len) = w := by
  apply List.ext_getElem (by rw [List.length_ofFn, len])
  intro i _ _
  rw [List.getElem_ofFn]
  rfl

def padded (p : Polynomial ℕ) (n : ℕ) (w : Fin (p.eval n) → Bool) : Fin (width p n) → Bool :=
  vector (List.ofFn w ++ List.replicate n false) (by simp [width])

theorem ofFn_padded (p : Polynomial ℕ) (n : ℕ) (w : Fin (p.eval n) → Bool) :
    List.ofFn (padded p n w) = List.ofFn w ++ List.replicate n false :=
  ofFn_vector _ _

theorem check (p : Polynomial ℕ) (V : ℕ × List Bool → Bool) (n : ℕ)
    (w : Fin (width p n) → Bool) :
    verify p V (List.ofFn w) = true ↔
      (List.ofFn w).drop (p.eval n) = List.replicate n false ∧
        V (n, (List.ofFn w).take (p.eval n)) = true := by
  simp only [verify, List.length_ofFn, readOrder_width, Bool.and_eq_true, decide_eq_true_eq]

def accepted (v : List Bool → Bool) (l : ℕ) :=
  (univ : Finset (Fin l → Bool)).filter fun w => v (List.ofFn w)

/-- Padding with fixed bits is parsimonious, including the empty witness. -/
theorem count (p : Polynomial ℕ) (V : ℕ × List Bool → Bool) (n : ℕ) :
    acceptCount V n (p.eval n) = (accepted (verify p V) (width p n)).card := by
  unfold acceptCount accepted
  apply card_bij (fun w _ => padded p n w)
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _, (check _ _ _ _).mpr ?_⟩
    rw [ofFn_padded, List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
    exact ⟨rfl, (mem_filter.mp hw).2⟩
  · intro w _ w' _ eq
    have words := congrArg List.ofFn eq
    rw [ofFn_padded, ofFn_padded] at words
    exact List.ofFn_injective (List.append_cancel_right words)
  · intro w hw
    obtain ⟨tail, ok⟩ := (check _ _ _ _).mp (mem_filter.mp hw).2
    have len : ((List.ofFn w).take (p.eval n)).length = p.eval n := by
      rw [List.length_take, List.length_ofFn, width, min_eq_left (Nat.le_add_right _ _)]
    refine ⟨vector _ len, mem_filter.mpr ⟨mem_univ _, ?_⟩, List.ofFn_injective ?_⟩
    · rw [ofFn_vector]
      exact ok
    · rw [ofFn_padded, ofFn_vector, ← tail, List.take_append_drop]

theorem of_sharp {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    ∃ (p : Polynomial ℕ) (v : List Bool → Bool), ComputableInPolyTime v encBits encBool ∧
      ∀ n, f n = (accepted v (width p n)).card := by
  obtain ⟨p, V, hv, eq⟩ := hf
  refine ⟨p, verify p V, verify_poly p hv, fun n => ?_⟩
  rw [eq, encUnary_apply, List.length_replicate, count]

end GraphCounting.Wilf.Prefix
