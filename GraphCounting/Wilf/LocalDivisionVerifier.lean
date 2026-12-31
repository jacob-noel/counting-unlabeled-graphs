module

public import GraphCounting.Wilf.LocalDivision
public import GraphCounting.Counting
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.WordCount

/-! # Counting witnesses from local carries

Section 8.2. The input encoding is arbitrary, so the same verifier construction
applies to unary orders and to indicator words of allowed degrees.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

abbrev Word (k : ℕ) := Fin k → Bool

/-- The verifier checks a position, recognizes the image of the injection,
recovers a word there and reads that word's signed contribution. -/
structure Reader (α : Type) where
  width : α → ℕ
  valid : α × List Bool → Bool
  reserved : α × List Bool → Bool
  inverse : α × List Bool → List Bool
  signed : α × List Bool → ℤ

namespace Reader

variable {α : Type} (D : Reader α)

/-- All four procedures are uniform and run in polynomial bit time.
The description width is available in unary. -/
structure Uniform (enc : α ↪ List Bool) : Prop where
  width : ComputableInPolyTime D.width enc encUnary
  valid : ComputableInPolyTime D.valid (encProd enc encBits) encBool
  reserved : ComputableInPolyTime D.reserved (encProd enc encBits) encBool
  inverse : ComputableInPolyTime D.inverse (encProd enc encBits) encBits
  signed : ComputableInPolyTime D.signed (encProd enc encBits) encIntBin

/-- Exact descriptions, including a unique padded name for each position.
Only the inverse and image test of the reservation need to be computed. -/
structure Codes (x : α) (G : Network) where
  b : ℕ
  position : G.Position ↪ Word (D.width x)
  copy : G.Copy ↪ Word b
  reserve : Word b ↪ G.Position
  check : ∀ w : Word (D.width x), D.valid (x, List.ofFn w) = true ↔ w ∈ Set.range position
  image : ∀ i, D.reserved (x, List.ofFn (position i)) = true ↔ i ∈ Set.range reserve
  recover : ∀ w, D.inverse (x, List.ofFn (position (reserve w))) = List.ofFn w
  read : ∀ c, D.signed (x, List.ofFn (copy c)) = G.sign c
  invalid : ∀ w : Word b, w ∉ Set.range copy → D.signed (x, List.ofFn w) = 0

/-- Positions outside the image all have zero correction. -/
def correction (a : α × List Bool) : ℤ :=
  if D.reserved a then D.signed (a.1, D.inverse a) else 0

def paths (a : α × List Bool) : ℕ :=
  if D.valid a then (1 + D.correction a).toNat else 0

/-- The last bit chooses one of the two possible continuations. -/
def verify (a : α × List Bool) : Bool :=
  let k := D.width a.1
  decide (binaryValue (a.2.drop k) < D.paths (a.1, a.2.take k))

variable {D} {enc : α ↪ List Bool}

theorem Uniform.verify_poly (h : D.Uniform enc) :
    ComputableInPolyTime D.verify (encProd enc encBits) encBool := by
  have x := fst enc encBits
  have w := snd enc encBits
  have k := h.width.comp x
  have corr : ComputableInPolyTime D.correction (encProd enc encBits) encIntBin :=
    h.reserved.ite (h.signed.comp (x.prod h.inverse)) (const 0)
  have count : ComputableInPolyTime D.paths (encProd enc encBits) encNat :=
    h.valid.ite (intBin_toNat.comp (intBin_add' (const 1) corr)) (const 0)
  exact binary_lt' (bitsBinaryValue.comp (bitsDropWithInput w k))
    (count.comp (x.prod (bitsTakeWithInput w k)))

namespace Codes

variable {x : α} {G : Network} (C : D.Codes x G)

/-- A correction on a reserved position is the decoded sign, including
zero for an invalid word. -/
theorem reserved_word (w : Word C.b) :
    D.correction (x, List.ofFn (C.position (C.reserve w))) = D.signed (x, List.ofFn w) := by
  have hr := (C.image (C.reserve w)).mpr ⟨w,rfl⟩
  simp only [correction, hr, ite_true, C.recover]

theorem outside (i : G.Position) (hi : i ∉ Set.range C.reserve) :
    D.correction (x, List.ofFn (C.position i)) = 0 := by
  simp only [correction, C.image, hi, ite_false]

theorem correction_range (i : G.Position) :
    -1 ≤ D.correction (x, List.ofFn (C.position i)) ∧
    D.correction (x, List.ofFn (C.position i)) ≤ 1 := by
  by_cases hi : i ∈ Set.range C.reserve
  · obtain ⟨w,rfl⟩ := hi
    rw [C.reserved_word]
    by_cases hw : w ∈ Set.range C.copy
    · obtain ⟨c,rfl⟩ := hw
      rw [C.read, Network.sign]
      rcases lt_trichotomy (G.carry c.1) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_iff_neg.mpr h]; decide
      · rw [h, Int.sign_zero]; decide
      · rw [Int.sign_eq_one_iff_pos.mpr h]; decide
    · rw [C.invalid w hw]; decide
  · rw [C.outside i hi]; decide

/-- The two embeddings account for every signed copy once. -/
theorem sum_correction :
    ∑ i : G.Position, D.correction (x, List.ofFn (C.position i)) =
      ∑ c : G.Copy, G.sign c := by
  symm
  calc
    _ = ∑ w : Word C.b, D.signed (x, List.ofFn w) :=
      Fintype.sum_of_injective C.copy C.copy.injective _ _ C.invalid (fun c => (C.read c).symm)
    _ = _ :=
      Fintype.sum_of_injective C.reserve C.reserve.injective _ _ C.outside
        (fun w => (C.reserved_word w).symm)

include C

private theorem paths_le_two (w : Word (D.width x)) :
    D.paths (x, List.ofFn w) ≤ 2 := by
  unfold paths
  split
  · rename_i valid
    obtain ⟨i,rfl⟩ := (C.check w).mp valid
    have h := C.correction_range i
    omega
  · exact Nat.zero_le _

theorem count_last_bit (w : Word (D.width x)) :
    ∑ t : Word 1, (if D.verify (x, List.ofFn w ++ List.ofFn t) then 1 else 0 : ℕ) =
      D.paths (x, List.ofFn w) := by
  have take (t : Word 1) : (List.ofFn w ++ List.ofFn t).take (D.width x) = List.ofFn w :=
    by simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn w) (l₂ := List.ofFn t))
  have drop (t : Word 1) : (List.ofFn w ++ List.ofFn t).drop (D.width x) = List.ofFn t :=
    by simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn w) (l₂ := List.ofFn t))
  simp only [verify, take, drop, decide_eq_true_eq, ← card_filter]
  exact card_filter_binaryValue_lt (n := 1) (C.paths_le_two w)

theorem position_sum :
    acceptCount D.verify x (D.width x + 1) =
      ∑ i : G.Position, D.paths (x, List.ofFn (C.position i)) := by
  have sum := Fintype.sum_of_injective C.position C.position.injective
    (fun i => D.paths (x, List.ofFn (C.position i))) (fun w => D.paths (x, List.ofFn w))
    (fun w hw => by simp only [paths, C.check, hw, ite_false]) (fun _ => rfl)
  rw [sum, acceptCount, card_filter,
    ← (Fin.appendEquiv (α := Bool) (D.width x) 1).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  change (∑ t : Word 1, if D.verify (x, List.ofFn (Fin.append w t)) then 1 else 0) = _
  simp only [List.ofFn_fin_append]
  exact C.count_last_bit w

/-- Each position contributes one plus its correction. -/
theorem count_eq {R : ℕ} (total : ∑ i, G.weight i = G.L * R) :
    acceptCount D.verify x (D.width x + 1) = R := by
  have paths (i : G.Position) : (D.paths (x, List.ofFn (C.position i)) : ℤ) =
      1 + D.correction (x, List.ofFn (C.position i)) := by
    simp only [Reader.paths, (C.check _).mpr ⟨i,rfl⟩, ite_true]
    have h := C.correction_range i
    exact Int.toNat_of_nonneg (by omega)
  rw [C.position_sum]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, G.count_positions total]
  simp_rw [paths]
  rw [sum_add_distrib, C.sum_correction]
  simp

end Codes

/-- Lemma 8.2. The polynomial-time length theorem adds unique zero padding
to reach a single polynomial in the input length. -/
theorem witnesses {R : α → ℕ} (h : D.Uniform enc)
    (realize : ∀ x, ∃ G : Network, (∑ i, G.weight i) = G.L * R x ∧ Nonempty (D.Codes x G)) :
    R ∈ SharpP enc := by
  have counts (x : α) : acceptCount D.verify x (D.width x + 1) = R x := by
    obtain ⟨G,total,⟨C⟩⟩ := realize x
    exact C.count_eq total
  have result := mem_SharpP_of_polyTime_length h.verify_poly (unary_add' h.width (const 1))
  simpa only [counts] using result

end Reader

end GraphCounting.Wilf.LocalDivision
