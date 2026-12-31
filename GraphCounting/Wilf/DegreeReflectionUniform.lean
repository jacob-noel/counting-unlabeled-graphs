module

public import GraphCounting.Wilf.DegreeReflectionTime

/-! # Polynomial-time transfer, inverse and image test

The state consists of either one vector of capped counts or one
adjacency matrix. The reverse machine consults the original vector
when reconstructing a step. The iteration bounds include malformed
inputs and all intermediate states.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

open Turing.MultiTapeTM ComputableInPolyTime

def width (n : ℕ) := n * (2 * (n * (2 * 1 + 1)) + 1)

theorem make_bound (n : ℕ) (f : ℕ → ℕ → Bool) :
    (encBoard (make n f)).length ≤ width n := by
  apply length_encList_le_mul (encList encBool) (by simp [make])
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply length_encList_le_mul encBool (by simp)
  intro v _
  cases v <;> decide

theorem perform_bound (n : ℕ) (back : Bool) (m : Move) (B : Board) :
    (encBoard (perform n back m B)).length ≤ width n := by
  unfold perform
  split <;> exact make_bound _ _

theorem tick_bound (n : ℕ) (b d : List ℕ) :
    (encList encUnary (tick n b d)).length ≤ n * (2*n+1) := by
  apply length_encList_le_mul encUnary (by simp [tick])
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  simpa only [encUnary_apply,List.length_replicate] using
    min_le_left n (changeDegree d (choose n b d) j)

variable {X : Type} {src : X ↪ List Bool} {n k m : X → ℕ}
  {B : X → Board} {b d : X → List ℕ}

theorem width_bound (hn : ComputableInPolyTime n src encUnary) :
    PolyBounded (fun x => (src x).length) (fun x => width (n x)) :=
  hn.polyBounded.mul (((PolyBounded.const 2).mul
    (hn.polyBounded.mul (.const (2 * 1 + 1)))).add (.const 1))

theorem ticks_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hk : ComputableInPolyTime k src encUnary) :
    ComputableInPolyTime (fun x => (tick (n x) (b x))^[k x] (d x)) src (encList encUnary) := by
  have par := fst src (encList encUnary)
  have row := hn.polyBounded.mul (((PolyBounded.const 2).mul hn.polyBounded).add (.const 1))
  apply iterateWith (step := fun x => tick (n x) (b x)) id' hk hd
    (tick_time (hn.comp par) (hb.comp par) (snd src (encList encUnary)))
    (hd.polyBounded_length.add row)
  intro x i _
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact (tick_bound _ _ _).trans (Nat.le_add_left _ _)

theorem send_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => send (n x) (b x) (B x)) src encBoard := by
  have par := fst src encBoard
  have board := snd src encBoard
  have size := hn.comp par
  have chosen := choose_time size (hb.comp par) (digits_time size board)
  apply iterateWith (step := fun x => applyStep (n x) (b x)) id'
    (unary_sub' hn (const 1)) hB (perform_time false size chosen board)
    (hB.polyBounded_length.add (width_bound hn))
  intro x i _
  cases i with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact (perform_bound _ _ _ _).trans (Nat.le_add_left _ _)

theorem restore_time (hn : ComputableInPolyTime n src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => restore (n x) (b x) (d x) (B x)) src encBoard := by
  have order := (listReverse encUnary).comp (range.comp (unary_sub' hn (const 1)))
  have p := fst (encProd src encBoard) encUnary
  have size := hn.comp p.fst'
  have target := hb.comp p.fst'
  have cur := ticks_time size target (hd.comp p.fst') (snd _ encUnary)
  have chosen := choose_time size target cur
  apply foldlWith (step := fun x => backStep (n x) (b x) (d x)) id' order hB
    (perform_time true size chosen p.snd') (hB.polyBounded_length.add (width_bound hn))
  intro x i _
  have limit (l : List ℕ) (g : Board)
      (hg : (encBoard g).length ≤ (encBoard (B x)).length + width (n x)) :
      (encBoard (l.foldl (backStep (n x) (b x) (d x)) g)).length ≤
        (encBoard (B x)).length + width (n x) := by
    induction l generalizing g with
    | nil => exact hg
    | cons k l ih => exact ih _ ((perform_bound _ _ _ _).trans (Nat.le_add_left _ _))
  exact limit _ _ (Nat.le_add_right _ _)

theorem accepts_time (hn : ComputableInPolyTime n src encUnary)
    (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime b src (encList encUnary))
    (hd : ComputableInPolyTime d src (encList encUnary))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => accepts (n x) (m x) (b x) (d x) (B x)) src encBool := by
  have r := restore_time hn hb hd hB
  exact bool_and' (bool_and' (decide_eq' (digits_time hn r) hd)
    (decide_eq' (unary_sum.comp hd) (unary_mul' (const 2) hm))) (decide_eq' (send_time hn hb r) hB)

end GraphCounting.Wilf.Degrees.Reflection.Machine
