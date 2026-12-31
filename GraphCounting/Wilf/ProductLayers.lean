module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Enumerating products of a fixed number of distinct factors

A depth-`j` recursion enumerates ordered choices and removes each chosen
factor before the next step. A final scan of the bounded output range
returns a duplicate-free list, in increasing order. This works for each
fixed `j`, in particular for the pair and triple layers.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Turing.MultiTapeTM ComputableInPolyTime

def candidates : ℕ → List ℕ → List ℕ
  | 0, _ => [1]
  | j+1, xs => xs.flatMap fun p => (candidates j (xs.filter (· != p))).map (p * ·)

theorem mem_candidates {j z : ℕ} {xs : List ℕ} :
    z ∈ candidates j xs ↔ ∃ s : Finset ℕ, s ⊆ xs.toFinset ∧ s.card = j ∧ ∏ p ∈ s, p = z := by
  induction j generalizing xs z with
  | zero => simp [candidates, eq_comm]
  | succ j ih =>
    rw [candidates, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hz⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨s, hs, card, rfl⟩ := ih.mp hy
      have sub (a : ℕ) (ha : a ∈ s) : a ∈ xs ∧ a ≠ p := by
        simpa using hs ha
      have fresh : p ∉ s := fun h => (sub p h).2 rfl
      refine ⟨insert p s, Finset.insert_subset (List.mem_toFinset.mpr hp) ?_, ?_, ?_⟩
      · exact fun a ha => List.mem_toFinset.mpr (sub a ha).1
      · rw [Finset.card_insert_of_notMem fresh, card]
      · rw [Finset.prod_insert fresh]
    · rintro ⟨s, hs, card, rfl⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      refine ⟨p, List.mem_toFinset.mp (hs hp), List.mem_map.mpr
        ⟨∏ a ∈ s.erase p, a, ih.mpr ⟨s.erase p, ?_, ?_, rfl⟩,
          Finset.mul_prod_erase s (fun a : ℕ => a) hp⟩⟩
      · intro a ha
        have h := Finset.mem_erase.mp ha
        simpa using And.intro (List.mem_toFinset.mp (hs h.2)) h.1
      · rw [Finset.card_erase_of_mem hp, card, Nat.succ_sub_one]

/-- Keep exactly the candidates up to `Q^j`, once each. -/
def products (j Q : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range (Q^j+1)).filter fun z => (candidates j xs).any (· == z)

theorem products_nodup (j Q : ℕ) (xs : List ℕ) : (products j Q xs).Nodup :=
  List.nodup_range.filter _

theorem products_finset (j Q : ℕ) {xs : List ℕ} (bound : ∀ p ∈ xs, p ≤ Q) :
    (products j Q xs).toFinset =
      (xs.toFinset.powersetCard j).image (fun s => ∏ p ∈ s, p) := by
  ext z
  simp only [List.mem_toFinset, products, List.mem_filter, List.mem_range, Nat.lt_succ_iff,
    List.any_eq_true, beq_iff_eq, exists_eq_right, mem_candidates, Finset.mem_image,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨_, s, hs, card, rfl⟩
    exact ⟨s, ⟨hs, card⟩, rfl⟩
  · rintro ⟨s, ⟨hs, card⟩, rfl⟩
    refine ⟨?_, s, hs, card, rfl⟩
    calc
      _ ≤ ∏ _ ∈ s, Q := Finset.prod_le_prod fun p hp => bound p (List.mem_toFinset.mp (hs hp))
      _ = _ := by rw [Finset.prod_const, card]

section Time

variable {X : Type} {src : X ↪ List Bool} {xs : X → List ℕ} {Q : X → ℕ}

@[fun_prop] theorem candidates_poly (j : ℕ)
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => candidates j (xs x)) src (encList encUnary) := by
  induction j generalizing X with
  | zero => exact const [1]
  | succ j ih =>
    simp only [candidates]
    apply flatMapWithInput hx
    have args := fst src encUnary
    have factor := snd src encUnary
    have filtered : ComputableInPolyTime
        (fun p : X × ℕ => (xs p.1).filter (· != p.2)) (encProd src encUnary) (encList encUnary) := by
      apply filterWithInput (hx.comp args)
      fun_prop
    apply mapWithInput (ih filtered)
    exact unary_mul' (factor.comp (fst _ encUnary)) (snd _ encUnary)

@[fun_prop] theorem products_poly (j : ℕ) (hQ : ComputableInPolyTime Q src encUnary)
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => products j (Q x) (xs x)) src (encList encUnary) := by
  unfold products
  apply filterWithInput (range.comp (unary_add' ((unary_pow j).comp hQ) (const 1)))
  apply anyWithInput ((candidates_poly j hx).comp (fst src encUnary))
  exact unary_beq (snd _ encUnary) ((snd src encUnary).comp (fst _ encUnary))

end Time
end GraphCounting.Wilf.PrimeSearch
