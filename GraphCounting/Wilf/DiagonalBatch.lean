module

public import GraphCounting.Wilf.HeadPresentation
public import GraphCounting.Wilf.Query

/-! # From the incidence table to any recovering sequence

We keep the incidence test of (6.1), its fixed alphabet and the batch together.
The bound is on the questions of that very batch. It holds for any
polynomial estimate of the side of the computation square.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Turing.MultiTapeTM ComputableInPolyTime Support Support.IncidenceVector

/-- Recovery of the §5 table for each fixed choice of the three alphabets.
The empty set has a unique label. The order and vector are packed into
one unary input as in §1.2. No promise is made below order six. -/
def RecoversIncidence (g : ℕ → ℕ) : Prop :=
  ∀ (A : Fin 4 → Type) [∀ j, Fintype (A j)] [Unique (A 0)],
    ∃ (t : UnaryPair.Tuple (Index A)) (row : ℕ → ℕ),
      Nonempty (Batch encUnary encUnary row g) ∧
      ∀ d ≥ 6, ∀ v, row (t.code (d,v)) = incidenceEntry A d v

/-- The final implication of Theorem 6.1. Pack precisely the entries of
the distinct list in (6.1), sum their values and remove the factorial.
The oracle need not itself belong to the counting class. -/
theorem hard_of_incidence {g : ℕ → ℕ} (recover : RecoversIncidence g) :
    ∀ f ∈ SharpP₁, Nonempty (Batch encUnary encUnary f g) := by
  intro f hf
  obtain ⟨m,α,finite,_,E,time,odd,list,_,_,count⟩ := HeadWindow.incidence_counts hf
  obtain ⟨t,row,⟨r⟩,entry⟩ := recover (Diagonal.alphabet α)
  let d n := 2 * m n
  have hd : ComputableInPolyTime d encUnary encUnary := unary_mul' (const 2) time
  let inputs n := (E n).map fun v => t.code (d n, v)
  have hp : ComputableInPolyTime inputs encUnary (encList encUnary) :=
    mapWithInput list (t.write.comp ((hd.comp (fst _ _)).prod (snd _ _)))
  have sum (n) : ((inputs n).map row).sum = (d n).factorial * f n := by
    have size : 6 ≤ d n := Nat.mul_le_mul_left 2 (odd n).1
    simp only [inputs, List.map_map]
    have eq : row ∘ (fun v => t.code (d n, v)) = Diagonal.incidenceTable α (d n) :=
      funext (entry _ size)
    rw [eq]
    exact (count n).2
  exact ⟨divideFactorial hd sum (sumRows hp r)⟩

/-- Section 7. Once the tile alphabet and the machine have been fixed,
the graph oracle receives one interval. Neither its position nor its
length depends on any answers. -/
theorem diagonal_batch {f : ℕ → ℕ} (hf : f ∈ SharpP₁) :
    ∃ (m : ℕ → ℕ) (α : Type) (_ : Fintype α) (T : Diagonal.Table α m f)
      (b : Batch encUnary encUnary f u),
      ComputableInPolyTime m encUnary encUnary ∧
      (∃ p : Polynomial ℕ, ∀ ℓ, m ℓ ≤ p.eval ℓ) ∧
      (∀ ℓ, 3 ≤ m ℓ ∧ m ℓ = 2*(m ℓ/2)+1) ∧
      classes T.presentation = 16 + 24 * Fintype.card (Diagonal.Tile α) ∧
      (∀ ℓ, Interval (classes T.presentation) (2*m ℓ) (b.queries ℓ)) ∧
      ∀ a ξ ℓ : ℕ, 0 < ℓ → m ℓ ≤ a*ℓ^ξ →
        ∀ N ∈ b.queries ℓ, let r := classes T.presentation
          N ≤ graphConstant r * (2*a)^(graphDegree r) * ℓ^(8976*ξ*r^2) := by
  obtain ⟨m,α,finite,T,_,time,odd,_,poly,card,_⟩ := HeadWindow.incidence_counts hf
  have pos (ℓ) : 0 < 2*m ℓ :=
    Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) (odd ℓ).1)
  obtain ⟨b,interval⟩ := graph_batch T.presentation (unary_mul' (const 2) time) pos
  refine ⟨m,α,finite,T,b,time,poly,odd,card,interval,?_⟩
  have hr : 0 < classes T.presentation := by rw [classes,card]; omega
  exact fun _ _ ℓ hℓ hm => (interval ℓ).side hr hℓ hm

end GraphCounting.Wilf.Query
