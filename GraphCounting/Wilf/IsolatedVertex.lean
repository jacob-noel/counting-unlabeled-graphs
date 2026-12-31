module

public import GraphCounting.Wilf.AllowedDegrees
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-! # Deleting an isolated vertex

Adding a single isolated vertex gives a bijection onto the complement of
the positive-degree classes. An isomorphism may move the extra vertex.
-/

@[expose] public section

namespace GraphCounting.Wilf

open SimpleGraph
open scoped Classical

noncomputable def noIsolates (n : ℕ) : ℕ := Degrees.count n (0 < ·)

namespace IsolatedVertex

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

private def extra (G : SimpleGraph (Fin n)) : SimpleGraph (Option (Fin n)) :=
  G.map (some : Fin n → Option (Fin n))

@[simp] private theorem none_left (x) : ¬(extra G).Adj none x := by
  simp [extra, map_adj']

@[simp] private theorem none_right (x) : ¬(extra G).Adj x none := by
  simp [extra, map_adj']

@[simp] private theorem some_some (i j) :
    (extra G).Adj (some i) (some j) ↔ G.Adj i j :=
  map_adj_apply (f := ⟨some, Option.some_injective _⟩)

private def extend (e : G ≃g H) : extra G ≃g extra H where
  toEquiv := e.toEquiv.optionCongr
  map_rel_iff' := by
    intro i j
    cases i <;> cases j <;> simp [e.map_adj_iff]

/-- An old vertex sent to the added vertex is isolated. Redirecting it to
the image of the added vertex therefore preserves its adjacency row. -/
private theorem redirect (e : extra G ≃g extra H) (i : Fin n) (v : Option (Fin n)) :
    (extra H).Adj (some (e.toEquiv.removeNone i)) v ↔ (extra H).Adj (e (some i)) v := by
  cases h : e.toEquiv (some i) with
  | some j => rw [Equiv.removeNone_some _ ⟨j, h⟩, h]
  | none =>
    rw [Equiv.removeNone_none _ h]
    obtain ⟨w, rfl⟩ := e.toEquiv.surjective v
    simp [e.map_adj_iff]

private def cancel (e : extra G ≃g extra H) : G ≃g H where
  toEquiv := e.toEquiv.removeNone
  map_rel_iff' := by
    intro i j
    rw [← some_some, redirect e, adj_comm, redirect e, e.map_adj_iff, some_some, adj_comm]

private def adjoin (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+1)) :=
  (extra G).comap (finSuccEquiv n)

private def isoExtra (G : SimpleGraph (Fin n)) : adjoin G ≃g extra G :=
  Iso.comap _ _

private theorem has_isolate (G : SimpleGraph (Fin n)) :
    ¬ Degrees.Passes (0 < ·) (adjoin G) := by
  intro h
  let i := (finSuccEquiv n).symm none
  have hz : (adjoin G).degree i = 0 := by
    rw [degree_eq_zero_iff_notMem_support]
    rintro ⟨j, ha⟩
    simp [adjoin, i] at ha
  exact (h i).ne' hz

/-- Choose any isolated vertex for deletion. -/
private theorem delete (H : SimpleGraph (Fin (n+1))) (h : ¬ Degrees.Passes (0 < ·) H) :
    ∃ G : SimpleGraph (Fin n), Nonempty (adjoin G ≃g H) := by
  unfold Degrees.Passes at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hz : H.degree i = 0 := Nat.eq_zero_of_not_pos hi
  have isolated : ∀ j, ¬ H.Adj i j :=
    fun j a => (H.degree_eq_zero_iff_notMem_support i).mp hz ⟨j, a⟩
  let e := (finSuccEquiv' i).symm
  let G := H.comap (fun v => e (some v))
  refine ⟨G, ⟨(isoExtra G).trans ⟨e, ?_⟩⟩⟩
  intro a b
  have he : e none = i := by simp [e]
  cases a <;> cases b <;> simp [G, he, isolated, show ∀ j, ¬ H.Adj j i from
    fun j h => isolated j h.symm]

private def insertClass : Quotient (graphIso n) →
    {q : Quotient (graphIso (n+1)) // ¬ Degrees.Allowed (0 < ·) q} :=
  Quotient.lift (fun G => ⟨Quotient.mk _ (adjoin G), has_isolate G⟩)
    fun G H ⟨e⟩ => Subtype.ext (Quotient.sound
      ⟨(isoExtra G).trans ((extend e).trans (isoExtra H).symm)⟩)

private theorem bijective (n : ℕ) : Function.Bijective (insertClass (n := n)) := by
  constructor
  · intro p q
    induction p, q using Quotient.inductionOn₂ with
    | _ G H =>
      intro eq
      obtain ⟨e⟩ : Nonempty (adjoin G ≃g adjoin H) := Quotient.exact (congrArg Subtype.val eq)
      exact Quotient.sound ⟨cancel ((isoExtra G).symm.trans (e.trans (isoExtra H)))⟩
  · rintro ⟨q, h⟩
    induction q using Quotient.inductionOn with
    | _ H =>
      obtain ⟨G, e⟩ := delete H h
      exact ⟨Quotient.mk _ G, Subtype.ext (Quotient.sound e)⟩

theorem card_with_isolate (n : ℕ) :
    Nat.card {q : Quotient (graphIso (n+1)) // ¬ Degrees.Allowed (0 < ·) q} = u n :=
  Nat.card_congr (Equiv.ofBijective _ (bijective n)).symm

end IsolatedVertex

theorem u_succ (n : ℕ) : u (n+1) = noIsolates (n+1) + u n := by
  let split := Equiv.sumCompl (Degrees.Allowed (n := n+1) (0 < ·))
  rw [u, ← Nat.card_congr split, Nat.card_sum,
    IsolatedVertex.card_with_isolate]
  rfl

/-- The first difference in Corollary 1.5. -/
theorem noIsolates_eq {n : ℕ} (h : 1 ≤ n) : noIsolates n = u n - u (n-1) := by
  cases n with
  | zero => omega
  | succ m => rw [u_succ]; simp

theorem noIsolates_zero : noIsolates 0 = u 0 := by
  rw [noIsolates, ← Degrees.unrestricted]
  exact Degrees.count_congr fun _ h => (Nat.not_lt_zero _ h).elim

theorem u_eq_sum (n : ℕ) : u n = ((List.range (n+1)).map noIsolates).sum := by
  induction n with
  | zero => simp [noIsolates_zero]
  | succ n ih =>
    rw [u_succ, ih, @List.range_succ (n+1), List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, add_comm]

end GraphCounting.Wilf
