import RepresentativeTime
import WitnessBoard
import MaskRadius
import GraphCounting.Wilf.DegreeTableReader

/-! # The fixed-radius branch of Theorem 1.3

The guessed n by n matrix has no auxiliary certificate. We check
the degree mask and compare the entire word with the matrix recovered
after canonization. Masks outside the fixed radius accept no words.
-/

namespace GraphCounting.Wilf.Degrees.Bounded

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Insertion.Upper Machine
open GraphCounting.Wilf.Degrees.Reflection.Machine (Board board encBoard)

def test (k : ℕ) (f : Board → Board) (p : List Bool × List Bool) : Bool :=
  let n := p.1.length
  let B := inputBoard n p.2
  smallMask k p.1 && decide (p.2.length = n*n) && passes p.1 B &&
    decide (matrixBits (Machine.recover f n B) = p.2)

theorem test_time (k : ℕ) {f : Board → Board} (hf : ComputableInPolyTime f encBoard encBoard) :
    ComputableInPolyTime (test k f) (encProd encBits encBits) encBool := by
  have bits := bitsToList.comp (fst encBits encBits)
  have word := bitsToList.comp (snd encBits encBits)
  have n := bits.length_list'
  have input := inputBoard_time n word
  exact bool_and' (bool_and' (bool_and' ((smallMask_poly k).comp (fst encBits encBits))
    (decide_eq' word.length_list' (unary_mul' n n))) (passes_time bits input))
    (decide_eq' (matrixBits_time (recover_time hf n input)) word)

open scoped Classical

variable {k : ℕ} {f : Board → Board}

def Computes (k : ℕ) (f : Board → Board) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), (∀ v, G.degree v ≤ 3*k+3) →
    f (board G) = board (Placement.simpleForm (3*k+3) G)

/-- The degree test is what justifies the degree promise on the
single call to the canonizer. -/
theorem test_eq (canon : Computes k f) (bits : List Bool)
    (small : radius bits.length (allowedSet bits) ≤ k)
    (w : Fin (bits.length * bits.length) → Bool) :
    test k f (bits,List.ofFn w) = verify k (bits,List.ofFn w) := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff]
  simp only [test, Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,
    smallMask_iff,small,inputBoard_eq,ofList_ofFn,Machine.passes_iff,true_and]
  by_cases ok : Passes (· ∈ allowedSet bits) (read bits.length w)
  · rw [recover_eq canon (within_of_passes small ok),matrixBits_eq]
    simp only [check,List.ofFn_injective.eq_iff]
  · simp [check,ok]

noncomputable def restricted (k : ℕ) (bits : List Bool) : ℕ :=
  if radius bits.length (allowedSet bits) ≤ k then R bits else 0

theorem test_count (canon : Computes k f) (bits : List Bool) :
    acceptCount (test k f) bits (bits.length * bits.length) = restricted k bits := by
  unfold restricted
  split
  next small =>
    rw [← bounded_count bits small]
    simp only [acceptCount,test_eq canon bits small]
  next large =>
    have fail := Bool.eq_false_iff.mpr (mt (smallMask_iff k bits).mp large)
    simp [acceptCount,test,fail]

theorem restricted_mem (k : ℕ) : restricted k ∈ SharpP encBits := by
  obtain ⟨f,time,canon⟩ := Placement.simpleForm_poly (show 2 ≤ 3*k+3 by omega)
  have eq : restricted k = fun bits => acceptCount (test k f) bits (bits.length * bits.length) :=
    funext fun bits => (test_count canon bits).symm
  rw [eq]
  exact mem_SharpP_of_polyTime_length (test_time k time)
    (unary_mul' bitsToList.length_list' bitsToList.length_list')

/-- A reader for the large-radius case can have arbitrary behavior
below its threshold. The two verifiers can have different witness lengths. -/
theorem allowed_of_large {g : List Bool → ℕ} (hg : g ∈ SharpP encBits)
    (correct : ∀ bits : List Bool, Insertion.Lower.cutoff ≤ radius bits.length (allowedSet bits) →
      g bits = R bits) : R ∈ SharpP encBits := by
  let k := Insertion.Lower.cutoff - 1
  have split := SharpP.ite_mem (smallMask_poly k) (restricted_mem k) hg
  refine Eq.mp (congrArg (· ∈ SharpP encBits) ?_) split
  funext bits
  simp only [smallMask_iff,restricted]
  split
  · rfl
  · apply correct
    unfold k at *
    omega

/-- The same local-division verifier handles all prepared networks.
The last bit of each witness selects one of its two continuations. -/
theorem allowed_of_table {D : LocalDivision.Reader Prepared} (uniform : D.Uniform encPrepared)
    (codes : DescribesTable D) : R ∈ SharpP encBits :=
  allowed_of_large (readLarge_mem uniform) (readLarge_eq codes)

/-- The signed-copy code is the last input to the verifier. The integer
weights, position codes and reservation are computed on the prepared network. -/
theorem allowed_of_descriptions {D : TableReader} (uniform : D.Uniform)
    (codes : D.Describes) : R ∈ SharpP encBits :=
  allowed_of_table (D.uniform uniform) (D.describes codes)

end GraphCounting.Wilf.Degrees.Bounded

#print axioms GraphCounting.Wilf.Degrees.Bounded.restricted_mem
