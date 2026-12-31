module

public import GraphCounting.Wilf.ClassCell
public import GraphCounting.Wilf.MarkerTime

/-! # Uniform decoding, including impossible entries

Only the populations and totals enter the choice of query. For
impossible sizes we use the empty layer, which needs no samples.
An out-of-range interaction gives zero and needs no digit.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers.ClassPairs

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {r B : ℕ} {S K : Fin r → ℕ} {A : Fin r × Fin r → ℕ}

abbrev validSizes (B : ℕ) (S K : Fin r → ℕ) :=
  ∀ i ∈ (univ : Finset (Fin r)), K i ≤ S i ∧ S i ≤ B*K i

abbrev validEntries (B : ℕ) (A : Fin r × Fin r → ℕ) :=
  ∀ a ∈ triangle (Fin r), A a ≤ B^2

def order (B : ℕ) (S K : Fin r → ℕ) :=
  if validSizes B S K then volume (classMarker r B) S else 0

def cap (B : ℕ) (S K : Fin r → ℕ) :=
  if validSizes B S K then ∑ i, K i else 0

def loss (B : ℕ) (S K : Fin r → ℕ) :=
  if validSizes B S K then requestedLoss B K else 0

def decode (B : ℕ) (S K : Fin r → ℕ) (A : Fin r × Fin r → ℕ) (value : ℕ) :=
  if validSizes B S K ∧ validEntries B A then readPositive B S K A value else 0

theorem order_le (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B) (K : Fin r → ℕ) :
    order B S K ≤ period r B * cap B S K := by
  unfold order cap
  split
  · rename_i good
    by_cases empty : ∑ i, K i = 0
    · have zero (i : Fin r) : S i = 0 := by
        have hk := sum_eq_zero_iff_of_nonneg (f := K) (fun _ _ => Nat.zero_le _) |>.mp empty i
          (mem_univ i)
        simpa [hk] using (good i (mem_univ _)).2
      simp [volume, zero]
    · exact (volume_lt_period hr hB sb).le.trans
        (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero empty))
  · exact Nat.zero_le _

theorem loss_le (B : ℕ) (S K : Fin r → ℕ) :
    loss B S K ≤ period r B * cap B S K := by
  unfold loss cap
  split
  · exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem decode_eq (hr : 0 < r) (hB : 0 < B) (sb : ∀ i, S i ≤ B)
    (K : Fin r → ℕ) (A : Fin r × Fin r → ℕ) :
    decode B S K A (Capped.layerCount (order B S K) (cap B S K) (period r B) (loss B S K)) =
      positiveCell S K A := by
  unfold decode
  split
  · rename_i good
    simp only [order, cap, loss, ite_eq_left good.1]
    exact readPositive_eq hr hB sb (fun i => (good.1 i (mem_univ _)).1.trans (sb i)) good.2
  · rename_i bad
    symm
    unfold positiveCell
    apply sum_eq_zero
    intro f hf
    obtain ⟨mem, same⟩ := mem_filter.mp hf
    exfalso
    apply bad
    refine ⟨fun i _ => ?_, fun a ha => (same a ha) ▸ positive_entry_bound sb mem a⟩
    obtain ⟨vol, card, pos⟩ := mem_positiveTuples.mp mem i
    constructor
    · rw [← vol, ← card]
      simpa using Multiset.card_nsmul_le_sum (a := 1) pos
    · by_cases hk : K i = 0
      · rw [hk, ← vol, Multiset.card_eq_zero.mp (card.trans hk)]
        simp
      · exact (sb i).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk))

section Time

variable {X : Type} {src : X ↪ List Bool}
  {b : X → ℕ} {s k : X → Fin r → ℕ} {a : X → Fin r × Fin r → ℕ} {value : X → ℕ}

theorem all_poly {α : Type} (t : Finset α) (P : X → α → Prop)
    [∀ x i, Decidable (P x i)]
    (hp : ∀ i, ComputableInPolyTime (fun x => decide (P x i)) src encBool) :
    ComputableInPolyTime (fun x => decide (∀ i ∈ t, P x i)) src encBool := by
  classical
  induction t using Finset.induction_on with
  | empty => simp; exact const true
  | @insert i t _ ih =>
    apply (decide_and (hp i) ih).of_enc_eq
    intro x
    simp

theorem validSizes_poly (hb : ComputableInPolyTime b src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => s x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => k x i) src encUnary) :
    ComputableInPolyTime (fun x => decide (validSizes (b x) (s x) (k x))) src encBool := by
  have sizes := all_poly univ (fun x i => k x i ≤ s x i ∧ s x i ≤ b x*k x i) fun i =>
    decide_and (unary_le' (hk i) (hs i)) (unary_le' (hs i) (unary_mul' hb (hk i)))
  apply sizes.of_enc_eq
  intro x
  simp [validSizes]

theorem readPositive_poly (hb : ComputableInPolyTime b src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => s x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => k x i) src encUnary)
    (ha : ∀ i, ComputableInPolyTime (fun x => a x i) src encUnary)
    (hv : ComputableInPolyTime value src encNat) :
    ComputableInPolyTime (fun x => readPositive (b x) (s x) (k x) (a x) (value x)) src encNat := by
  let w (x : X) := classMarker r (b x)
  have hw (i : Fin r) : ComputableInPolyTime (fun x => w x i) src encUnary :=
    classMarker_poly hb i
  have powers := binary_prod_poly univ (a := fun x i => w x i ^ k x i)
    fun i => binary_pow' (unary_to_binary.comp (hw i)) (hk i)
  have facts := binary_prod_poly univ (a := fun x i => (s x i).factorial)
    fun i => binary_factorial.comp (hs i)
  have V := volume_poly hw hs
  have D := binary_mul' (binary_factorial.comp V) (binary_pow' (const 2) (unary_div' V (const 2)))
  have scaled := binary_div' (binary_mul' (binary_mul' powers facts) hv) D
  exact binary_mod' (binary_div' scaled (binary_pow' (const 2) (code_poly hw ha)))
    (binary_pow' (const 2) (scale_poly r hb))

theorem decode_poly (hb : ComputableInPolyTime b src encUnary)
    (hs : ∀ i, ComputableInPolyTime (fun x => s x i) src encUnary)
    (hk : ∀ i, ComputableInPolyTime (fun x => k x i) src encUnary)
    (ha : ∀ i, ComputableInPolyTime (fun x => a x i) src encUnary)
    (hv : ComputableInPolyTime value src encNat) :
    ComputableInPolyTime (fun x => decode (b x) (s x) (k x) (a x) (value x)) src encNat := by
  have entries := all_poly (triangle (Fin r)) (fun x i => a x i ≤ (b x)^2)
    fun i => unary_le' (ha i) ((unary_pow 2).comp hb)
  have matrix : ComputableInPolyTime (fun x => decide (validEntries (b x) (a x))) src encBool := by
    apply entries.of_enc_eq
    intro x
    simp [validEntries]
  exact ite_decide (decide_and (validSizes_poly hb hs hk) matrix)
    (readPositive_poly hb hs hk ha hv) (const 0)

end Time

end GraphCounting.Wilf.Markers.ClassPairs
