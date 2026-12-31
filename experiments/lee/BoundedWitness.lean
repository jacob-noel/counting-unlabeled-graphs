import BoundedForm
import GraphCounting.Wilf.FiniteGraphs

/-! # Exactly one witness for each class in the bounded-radius case

A witness is a full adjacency matrix. Read the edges present in
both directions and test the degrees. Comparing the entire witness
with the canonical matrix also checks symmetry and the diagonal.
-/

noncomputable section

namespace GraphCounting.Wilf.Degrees.Bounded

open Cslib.BitString Cslib.Complexity FiniteGraphs Insertion.Upper
open scoped Classical

variable {n k : ℕ} {S : Finset ℕ} {G : SimpleGraph (Fin n)}

def read (n : ℕ) (w : Fin (n*n) → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ block w i j = true ∧ block w j i = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem read_matrix (G : SimpleGraph (Fin n)) : read n (matrix G) = G := by
  apply SimpleGraph.ext
  funext i j
  apply propext
  have entry (i j : Fin n) : block (matrix G) i j = true ↔ G.Adj i j := by
    simp [matrix,block_apply]
  change _ ≠ _ ∧ _ ∧ _ ↔ _
  rw [entry,entry]
  exact ⟨fun h => h.2.1,fun e => ⟨e.ne,e,e.symm⟩⟩

def check (k : ℕ) (S : Finset ℕ) (n : ℕ) (w : Fin (n*n) → Bool) : Prop :=
  let G := read n w
  Passes (· ∈ S) G ∧ matrix (representative k G) = w

def verify (k : ℕ) (p : List Bool × List Bool) : Bool :=
  let n := p.1.length
  decide (p.2.length = n*n ∧ check k (allowedSet p.1) n (ofList (n*n) p.2))

theorem verify_iff (bits : List Bool) (w : Fin (bits.length*bits.length) → Bool) :
    verify k (bits,List.ofFn w) = true ↔ check k (allowedSet bits) bits.length w := by
  simp [verify,ofList_ofFn]

theorem within_of_passes (h : radius n S ≤ k) (ok : Passes (· ∈ S) G) : Within k G :=
  fun v => (radius_bound n S _ (ok v)).trans h

abbrev Accepted (n k : ℕ) (S : Finset ℕ) :=
  {w : Fin (n*n) → Bool // check k S n w}

def project (w : Accepted n k S) : {q : Quotient (graphIso n) // Allowed (· ∈ S) q} :=
  ⟨Quotient.mk (graphIso n) (read n w.val),w.property.1⟩

theorem project_bijective (h : radius n S ≤ k) :
    Function.Bijective (project (n := n) (k := k) (S := S)) := by
  constructor
  · intro w z eq
    have iso : Nonempty (read n w.val ≃g read n z.val) :=
      Quotient.exact (congrArg Subtype.val eq)
    have same := representative_same (within_of_passes h w.property.1)
      (within_of_passes h z.property.1) iso
    exact Subtype.ext (w.property.2.symm.trans ((congrArg matrix same).trans z.property.2))
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ G =>
      change Passes (· ∈ S) G at hq
      have good := within_of_passes h hq
      obtain ⟨e⟩ := representative_iso good
      have ok := (passes_iff _ e).mp hq
      have fixed := representative_same good (within_of_passes h ok) ⟨e⟩
      have test : check k S n (matrix (representative k G)) := by
        unfold check
        rw [read_matrix]
        exact ⟨ok,congrArg matrix fixed.symm⟩
      refine ⟨⟨_,test⟩,Subtype.ext ?_⟩
      change Quotient.mk (graphIso n) (read n (matrix (representative k G))) = _
      rw [read_matrix]
      exact Quotient.sound (show Nonempty (representative k G ≃g G) from ⟨e.symm⟩)

theorem bounded_count (bits : List Bool) (small : radius bits.length (allowedSet bits) ≤ k) :
    acceptCount (verify k) bits (bits.length * bits.length) = R bits := by
  rw [allowed_count,count,← Nat.card_congr (Equiv.ofBijective _ (project_bijective small))]
  unfold Accepted
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [acceptCount,verify_iff]

end GraphCounting.Wilf.Degrees.Bounded

#print axioms GraphCounting.Wilf.Degrees.Bounded.bounded_count
