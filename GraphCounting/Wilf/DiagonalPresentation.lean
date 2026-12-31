module

public import GraphCounting.Wilf.DiagonalRecipe
public import GraphCounting.Wilf.IncidenceBatch
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Fin

/-! # The exact incidence table used in the reduction

The compilation fixes the alphabets and every coordinate of the table.
Both the nonadaptive reduction and the list version of (6.1) use the
same test on these coordinates.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Drawing Tiles Support Support.IncidenceVector Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {α : Type} [Fintype α]

private def edgeEquiv : Edge α ≃ Tag ⊕ Bool ⊕ Tag ⊕ (Bool × Bool × Data α) where
  toFun
    | .filler c => .inl c
    | .plain a => .inr (.inl a)
    | .arrow c => .inr (.inr (.inl c))
    | .cell r k x => .inr (.inr (.inr (r,k,x)))
  invFun
    | .inl c => .filler c
    | .inr (.inl a) => .plain a
    | .inr (.inr (.inl c)) => .arrow c
    | .inr (.inr (.inr (r,k,x))) => .cell r k x
  left_inv := by rintro (_|_|_|_) <;> rfl
  right_inv := by rintro (_|_|_|⟨_,_,_⟩) <;> rfl

/-- The extra class is the sole label of layer zero. -/
theorem classes (α : Type) [Fintype α] :
    Fintype.card (Colour (alphabet α)) = 16 + 24 * Fintype.card (Tile α) := by
  rw [Fintype.card_sigma,Fin.sum_univ_four]
  change Fintype.card Unit + Fintype.card Tag + Fintype.card (Edge α) + Fintype.card (Face α) = _
  rw [Fintype.card_congr edgeEquiv]
  simp [Tag,Face,Data]
  omega

abbrev Vector (α : Type) := Index (alphabet α) → ℕ

structure Table (α : Type) [Fintype α] (m f : ℕ → ℕ) where
  test : ℕ → Vector α → Bool
  time : ComputableInPolyTime (Function.uncurry test)
    (encProd encUnary (encPi encUnary)) encBool
  count : ∀ n, (PrimeSearch.familyLabels (2*m n) (what (A := alphabet α)) (test n)).card =
    (2*m n).factorial * f n

variable {m ℓ b f : ℕ → ℕ}

def Table.presentation (T : Table α m f) : Presentation (fun n => 2*m n) f := by
  let := colourOrder (alphabet α)
  exact ⟨Colour (alphabet α),tier (alphabet α),Index (alphabet α),what,T.test,T.time,T.count⟩

theorem Table.classes (T : Table α m f) :
    @Fintype.card T.presentation.Label T.presentation.finiteLabels =
      16 + 24 * Fintype.card (Tile α) := Diagonal.classes α

/-- The table of §5, defined directly on assignments of letters to
subsets. Its auxiliary empty layer has one possible letter. -/
def incidenceTable (α : Type) [Fintype α] (d : ℕ) (v : Vector α) : ℕ :=
  Nat.card {p : Canvas (Fin d) α // (fun i => quantity p (what i)) = v}

theorem incidenceTable_eq (α : Type) [Fintype α] {d : ℕ} (hd : 0 < d) :
    incidenceTable α d = Query.table d (what (A := alphabet α)) :=
  funext fun v => (Query.table_assignments hd _ v).symm

/-- The list in (6.1) consists of actual vectors, with one entry per
letter, containment and union of pair letters. -/
theorem Table.enumerate (T : Table α m f) (hm : ComputableInPolyTime m encUnary encUnary)
    (pos : ∀ n, 0 < m n) :
    ∃ E : ℕ → List (Vector α),
      ComputableInPolyTime E encUnary (encList (encPi encUnary)) ∧
      ∀ n, (E n).Nodup ∧ ((E n).map (incidenceTable α (2*m n))).sum =
        (2*m n).factorial * f n := by
  obtain ⟨E,time,spec⟩ := IncidenceList.enumerate (unary_mul' (const 2) hm) T.time
  refine ⟨E,time,fun n => ⟨(spec n).1,?_⟩⟩
  rw [incidenceTable_eq α (Nat.mul_pos (by decide) (pos n)),← List.sum_toFinset _ (spec n).1, (spec n).2,Query.table_sum
    (Nat.mul_pos (by decide) (pos n)),T.count]

variable [Nonempty α]

theorem count_paintings (hm : ComputableInPolyTime m encUnary encUnary)
    (hl : ComputableInPolyTime ℓ encUnary encUnary) (hb : ComputableInPolyTime b encUnary encUnary)
    (R : Rules α) (L W : Test α) (n : ℕ) (odd : m n = 2*(m n/2)+1) :
    Nat.card {p : Canvas (Fin (2*m n)) α // (rules hm hl hb R L W).Holds n p ∧
        (∑ s, quantity p (exterior α s)) = 4*m n} =
      (2*m n).factorial * Nat.card {A : Square (m n) α // Good R L W (ℓ n) (b n) A} := by
  rw [← valid_count odd]
  apply Nat.card_congr
  refine ⟨fun p => ⟨view p.val, ((rules_iff hm hl hb R L W n odd p.val).mp p.property).1⟩,
    fun d => ⟨assemble d.val d.val.faces, (rules_iff hm hl hb R L W n odd _).mpr ?_⟩,
    fun p => Subtype.ext ?_,fun d => Subtype.ext (view_assemble d.val d.val.faces)⟩
  · simp [d.property]
  · change assemble (view p.val) (view p.val).faces = p.val
    rw [← ((rules_iff hm hl hb R L W n odd p.val).mp p.property).2,assemble_view]

omit [Nonempty α] in
private theorem from_recipe (r : Plan α) (base : Uses r)
    (hm : ComputableInPolyTime m encUnary encUnary) (pos : ∀ n, 0 < m n)
    (count : ∀ n, Nat.card {p : Canvas (Fin (2*m n)) α // r.Holds n p ∧
        (∑ s, quantity p (exterior α s)) = 4*m n} = (2*m n).factorial * f n) :
    Nonempty (Table α m f) := by
  have readAll : ∀ i, Reads (Sum.elim r.what (exterior α) i) := by
    rintro (i|i)
    · exact base i
    · exact reads_population _ _ _
  choose g poly eq using readAll
  let read (v : Vector α) (i : r.Index ⊕ Fin 4) := g i v
  have time : ComputableInPolyTime read (encPi encUnary) (encPi encUnary) :=
    ComputableInPolyTime.pi poly
  let total := fun n => 4*m n
  let test (n : ℕ) (v : Vector α) := r.checkTotal total n (read v)
  refine ⟨⟨test,?_,?_⟩⟩
  · exact (r.checkTotal_poly (ι := Fin 4) (unary_mul' (const 4) hm)).comp
      ((fst _ _).prod (time.comp (snd _ _)))
  · intro n
    have size : 0 < 2*m n := Nat.mul_pos (by decide) (pos n)
    rw [familyLabels_card _ _ size (Fintype.card_fin _),← count n]
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro a
    have same : read (fun i => quantity a (what i)) =
        fun i => quantity a (Sum.elim r.what (exterior α) i) := funext fun i => eq i _ a
    simp [test,same,Recipe.checkTotal,total]

theorem compile (hm : ComputableInPolyTime m encUnary encUnary)
    (hl : ComputableInPolyTime ℓ encUnary encUnary) (hb : ComputableInPolyTime b encUnary encUnary)
    (odd : ∀ n, m n = 2*(m n/2)+1) (R : Rules α) (L W : Test α)
    (count : ∀ n, Nat.card {A : Square (m n) α // Good R L W (ℓ n) (b n) A} = f n) :
    Nonempty (Table α m f) := by
  refine from_recipe (rules hm hl hb R L W) ?_ hm (fun n => by have := odd n; omega) ?_
  · simp [rules,setup,tally,matching,Recipe.allow]
  · intro n
    rw [count_paintings hm hl hb R L W n (odd n),count n]

end GraphCounting.Wilf.Diagonal
