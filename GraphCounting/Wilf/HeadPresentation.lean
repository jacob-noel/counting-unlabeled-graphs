module

public import GraphCounting.Wilf.HeadTableau
public import GraphCounting.Wilf.DiagonalPresentation
public import GraphCounting.Wilf.Sweep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.GCongr

/-! # The diagonal square of an actual unary verifier

Take two extra rows beyond a polynomial upper bound on the simulation
time. The bound already dominates both prefix lengths. The single-head
run is absorbing after its verdict, so it is read at the bottom row.
-/

@[expose] public section

namespace GraphCounting.Wilf.HeadWindow

open Turing Turing.MultiTapeTM ComputableInPolyTime Cslib

def ticks (k l t : ℕ) := 4 * (2*k+10)^2 * (t+1) * (l+t+1) + 1

def side (k c d : ℕ) (p : Polynomial ℕ) (n : ℕ) :=
  let l := Prefix.width p n
  2 + ticks k l (c*(l+1)^d)

theorem side_poly (k c d : ℕ) (p : Polynomial ℕ) :
    ComputableInPolyTime (side k c d p) encUnary encUnary := by
  have len := Prefix.width_poly p
  have time := unary_mul' (const c) ((unary_pow d).comp (unary_add' len (const 1)))
  have factor := unary_mul' (const (4*(2*k+10)^2)) (unary_add' time (const 1))
  have work := unary_mul' factor (unary_add' (unary_add' len time) (const 1))
  exact unary_add' (const 2) (unary_add' work (const 1))

theorem room (k c d : ℕ) (p : Polynomial ℕ) (n : ℕ) :
    Prefix.width p n + 2 ≤ side k c d p n := by
  have large (l t : ℕ) : l ≤ ticks k l t := by
    have h := Nat.le_mul_of_pos_left (l+t+1) (show 0 < 4 * (2*k+10)^2 * (t+1) by positivity)
    unfold ticks
    omega
  rw [Nat.add_comm]
  exact Nat.add_le_add_left (large _ _) 2

/-- The sweep bound is odd and already dominates both track lengths.
Thus adding two gives the least odd side with the required spare space. -/
theorem side_spec (k c d : ℕ) (p : Polynomial ℕ) (n : ℕ) :
    3 ≤ side k c d p n ∧ side k c d p n = 2*(side k c d p n / 2) + 1 := by
  unfold side ticks
  dsimp only
  simp only [Nat.mul_assoc]
  omega

variable {k : ℕ} {Q : Type} [Fintype Q] (tm : MultiTapeTM k Bool Q)

noncomputable def verifier : Machine (Sweep.State tm) (Sweep.Cell k) :=
  ⟨Sweep.initialCell k, Sweep.initialState tm, Sweep.verdict tm true, Sweep.rule tm⟩

theorem verifier_result {x : List Bool} {p : Polynomial ℕ} {c d n t s : ℕ} {b : Bool}
    (hx : x.length = Prefix.width p n) (ht : t ≤ c*(x.length+1)^d)
    (h : tm.ComputesInTimeAndSpace x [b] t s) :
    ((verifier tm).config x (side k c d p n - 1)).state = (verifier tm).accept ↔ b = true := by
  have le : ticks k x.length t ≤ side k c d p n - 1 := by
    have mono : ticks k x.length t ≤ ticks k x.length (c*(x.length+1)^d) := by
      unfold ticks
      gcongr
    rw [hx] at mono ⊢
    dsimp only [side]
    omega
  have halt := Sweep.simulation tm h le
  exact (congrArg (· = Sweep.verdict tm true) halt).to_iff.trans (Sweep.verdict_injective tm).eq_iff

/-- Compile the verifier once for every input length. The alphabet
includes the three symbols of each window and their exterior marks. -/
theorem compile {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    ∃ (m : ℕ → ℕ) (α : Type) (_ : Fintype α),
      ComputableInPolyTime m encUnary encUnary ∧
      (∀ n, 3 ≤ m n ∧ m n = 2*(m n/2)+1) ∧ Nonempty (Diagonal.Table α m f) := by
  classical
  obtain ⟨p, v, hv, counts⟩ := Prefix.of_sharp hf
  obtain ⟨t, s, ht, _, k, Q, finite, tm, run⟩ := hv
  let := Fintype.ofFinite Q
  obtain ⟨c, d, bound⟩ := polynomiallyBounded_iff_le.mp ht
  let m := side k c d p
  have hm : ComputableInPolyTime m encUnary encUnary := side_poly k c d p
  have pos (n : ℕ) : 0 < m n := lt_of_lt_of_le (by omega) (room k c d p n)
  let A := Windows.Triple (Letter (Sweep.State tm) (Sweep.Cell k))
  let : Nonempty A := ⟨none,.inl (false,false,none),none⟩
  refine ⟨m,A,inferInstance,hm,side_spec k c d p,?_⟩
  apply Diagonal.compile hm id' (Prefix.width_poly p) (fun n => (side_spec k c d p n).2)
    (Windows.tiles (verifier tm).rules) Machine.inputTile Machine.witnessTile
  intro n
  unfold Diagonal.Good
  rw [counts]
  have capacity : Prefix.width p n ≤ m n :=
    (Nat.le_add_right _ 2).trans (room k c d p n)
  have input : n ≤ m n := (Nat.le_add_left n (p.eval n)).trans capacity
  apply (verifier tm).grid_count (pos n) input capacity
  intro x len
  exact verifier_result tm len (bound x.length) (run x)

/-- Theorem 6.1. The algorithm returns distinct full incidence vectors
on 2m vertices whose table entries have the claimed factorial sum. -/
theorem incidence_counts {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    ∃ (m : ℕ → ℕ) (α : Type) (_ : Fintype α) (T : Diagonal.Table α m f)
      (E : ℕ → List (Diagonal.Vector α)),
      ComputableInPolyTime m encUnary encUnary ∧
      (∀ n, 3 ≤ m n ∧ m n = 2*(m n/2)+1) ∧
      ComputableInPolyTime E encUnary (encList (encPi encUnary)) ∧
      (∃ bound : Polynomial ℕ, ∀ n, m n ≤ bound.eval n) ∧
      @Fintype.card T.presentation.Label T.presentation.finiteLabels =
        16 + 24 * Fintype.card (Diagonal.Tile α) ∧
      ∀ n, (E n).Nodup ∧ ((E n).map (Diagonal.incidenceTable α (2*m n))).sum =
        (2*m n).factorial * f n := by
  obtain ⟨m,α,finite,hm,odd,⟨T⟩⟩ := compile hf
  obtain ⟨E,time,spec⟩ := T.enumerate hm (fun n => lt_of_lt_of_le (by decide) (odd n).1)
  obtain ⟨bound,le⟩ := hm.polyBounded_length.exists_polynomial
  simp only [encUnary_apply,List.length_replicate] at le
  exact ⟨m,α,finite,T,E,hm,odd,time,⟨bound,le⟩,T.classes,spec⟩

theorem presents : PresentsCounting := by
  intro f hf
  obtain ⟨m,α,finite,T,_,hm,odd,_⟩ := incidence_counts hf
  exact ⟨fun n => 2*m n, unary_mul' (const 2) hm,
    fun n => Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (odd n).1), ⟨T.presentation⟩⟩

end GraphCounting.Wilf.HeadWindow
