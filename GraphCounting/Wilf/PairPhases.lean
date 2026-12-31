module

public import GraphCounting.Wilf.Cycles

/-! Representatives of possible edge orbits. On one cycle only the
shorter distance matters. On two ordered cycles the relative phase is
well-defined modulo the gcd of their lengths. -/

@[expose] public section

namespace GraphCounting.Wilf

noncomputable section

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- Use the earlier cycle as first endpoint. -/
def slots (C D : Cycles σ) : ℕ :=
  if C < D then (cycleLen C).gcd (cycleLen D)
  else if C = D then cycleLen C / 2
  else 0

/-- Start at distance one for a single cycle, at zero for two cycles. -/
def offset (C D : Cycles σ) (a : ℕ) : ℕ :=
  if C = D then a + 1 else a

abbrev Slot (σ : Equiv.Perm (Fin n)) :=
  Σ p : Cycles σ × Cycles σ, Fin (slots p.1 p.2)

private theorem slot_le (C D : Cycles σ) (a : Fin (slots C D)) : C ≤ D := by
  by_contra! h
  have ha := a.isLt
  simp [slots, h.not_gt, h.ne'] at ha

private theorem offset_lt (C D : Cycles σ) (a : Fin (slots C D)) :
    offset C D a.val < (cycleLen C).gcd (cycleLen D) := by
  have ha := a.isLt
  rcases (slot_le C D a).eq_or_lt with rfl | h
  · simp only [slots, lt_self_iff_false, ↓reduceIte, offset, Nat.gcd_self] at *
    omega
  · simpa [offset, slots, h, h.ne] using ha

theorem slot_ne (C D : Cycles σ) (a : Fin (slots C D)) :
    C.out ≠ (σ ^ offset C D a.val) D.out := by
  intro h
  have hCD : C = D := by simpa using congrArg (classOf σ) h
  subst D
  have hl := offset_lt C C a
  rw [Nat.gcd_self] at hl
  have hp : 0 < offset C C a.val := by simp [offset]
  exact (Nat.le_of_dvd hp ((phase_zero_iff C).mp h.symm)).not_gt hl

/-- The first endpoint is placed at phase zero. -/
def slotOrbit (σ : Equiv.Perm (Fin n)) : Slot σ → PairOrbit σ
  | ⟨(C, D), a⟩ => pairClass σ _ _ (slot_ne C D a)

theorem pairClass_eq_iff {x y z w : Fin n} (hx : x ≠ y) (hz : z ≠ w) :
    pairClass σ x y hx = pairClass σ z w hz ↔
    ∃ k : ℕ, (σ ^ k) x = z ∧ (σ ^ k) y = w ∨ (σ ^ k) x = w ∧ (σ ^ k) y = z :=
  Quotient.eq

/-- Two distinct cycles give one residue class modulo their gcd.
Use the Chinese remainder theorem to rotate the second endpoint without
moving the first. -/
private theorem cross_slot (C D : Cycles σ) (hlt : C < D) (b : ℕ)
    (hne : C.out ≠ (σ ^ b) D.out) :
    ∃ s, slotOrbit σ s = pairClass σ _ _ hne := by
  let g := (cycleLen C).gcd (cycleLen D)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (cycleLen_pos C)
  let a : Fin (slots C D) := ⟨b % g, by simpa [slots, hlt, g] using Nat.mod_lt b hg⟩
  have ha : a.val ≤ b := Nat.mod_le _ _
  have hd : g ∣ b - a.val := (Nat.mod_modEq b g).dvd'
  obtain ⟨k, h0, h1⟩ := Nat.chineseRemainder' (n := cycleLen C) (m := cycleLen D)
    (Nat.modEq_zero_iff_dvd.mpr hd).symm
  refine ⟨⟨(C, D), a⟩, (pairClass_eq_iff (slot_ne _ _ a) hne).mpr ?_⟩
  refine ⟨k, Or.inl ⟨(phase_zero_iff C).mpr (Nat.modEq_zero_iff_dvd.mp h0), ?_⟩⟩
  rw [offset, ite_eq_right hlt.ne, ← Equiv.Perm.mul_apply, ← pow_add]
  apply (phase_eq_iff D).mpr
  simpa [Nat.sub_add_cancel ha] using h1.add_right a.val

/-- A distance larger than half a cycle is represented in the other
direction, exchanging the endpoints. -/
private theorem within_slot (C : Cycles σ) (b : ℕ) (hb : b < cycleLen C)
    (hne : C.out ≠ (σ ^ b) C.out) :
    ∃ s, slotOrbit σ s = pairClass σ _ _ hne := by
  have hpos : 0 < b := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
  by_cases h : b ≤ cycleLen C / 2
  · let a : Fin (slots C C) := ⟨b-1, by simp [slots]; omega⟩
    have ha : offset C C a.val = b := by simp [offset, a, Nat.sub_add_cancel hpos]
    refine ⟨⟨(C, C), a⟩, (pairClass_eq_iff (slot_ne _ _ a) hne).mpr ?_⟩
    exact ⟨0, Or.inl ⟨rfl, by simp [ha]⟩⟩
  · let a : Fin (slots C C) := ⟨cycleLen C-b-1, by simp [slots]; omega⟩
    have ha : b + offset C C a.val = cycleLen C := by simp [offset, a]; omega
    refine ⟨⟨(C, C), a⟩, (pairClass_eq_iff (slot_ne _ _ a) hne).mpr ?_⟩
    refine ⟨b, Or.inr ⟨rfl, ?_⟩⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, ha]
    exact (phase_zero_iff C).mpr (dvd_refl _)

private theorem slot_at_origin (C : Cycles σ) (y : Fin n)
    (hle : C ≤ classOf σ y) (hne : C.out ≠ y) :
    ∃ s, slotOrbit σ s = pairClass σ _ _ hne := by
  generalize hD : classOf σ y = D at hle
  obtain ⟨b, hb, rfl⟩ := phase_exists D y hD
  rcases hle.eq_or_lt with rfl | hlt
  · exact within_slot C b hb hne
  · exact cross_slot C D hlt b hne

private theorem slot_ordered (x y : Fin n)
    (hle : classOf σ x ≤ classOf σ y) (hne : x ≠ y) :
    ∃ s, slotOrbit σ s = pairClass σ _ _ hne := by
  let C := classOf σ x
  have hc : σ.SameCycle x C.out := Quotient.exact (classOf_out σ C).symm
  obtain ⟨k, _, hk⟩ := hc.exists_pow_eq'
  have ho : C.out ≠ (σ ^ k) y := hk ▸ (σ ^ k).injective.ne hne
  obtain ⟨s, hs⟩ := slot_at_origin C ((σ ^ k) y) (by rwa [classOf_pow]) ho
  exact ⟨s, hs.trans ((pairClass_eq_iff hne ho).mpr ⟨k, Or.inl ⟨hk, rfl⟩⟩).symm⟩

theorem slotOrbit_surjective (σ : Equiv.Perm (Fin n)) : Function.Surjective (slotOrbit σ) := by
  intro q
  refine Quotient.inductionOn q ?_
  rintro ⟨⟨x, y⟩, hne⟩
  rcases le_total (classOf σ x) (classOf σ y) with h | h
  · exact slot_ordered x y h hne
  · obtain ⟨s, hs⟩ := slot_ordered y x h (Ne.symm hne)
    exact ⟨s, hs.trans (pairClass_swap σ y x (Ne.symm hne))⟩

/-- A simultaneous rotation preserves the phase difference modulo the gcd. -/
private theorem same_phase (C D : Cycles σ) (a b : Fin (slots C D)) (k : ℕ)
    (hC : (σ ^ k) C.out = C.out)
    (hD : (σ ^ k) ((σ ^ offset C D a.val) D.out) = (σ ^ offset C D b.val) D.out) :
    a = b := by
  rw [← Equiv.Perm.mul_apply, ← pow_add] at hD
  have h₁ := Nat.modEq_zero_iff_dvd.mpr ((phase_zero_iff C).mp hC)
  have h₂ := (phase_eq_iff D).mp hD
  have h₃ : offset C D a.val ≡ offset C D b.val [MOD (cycleLen C).gcd (cycleLen D)] := by
    apply (h₁.of_dvd (Nat.gcd_dvd_left _ (cycleLen D))).add_left_cancel
    rw [zero_add]
    exact h₂.of_dvd (Nat.gcd_dvd_right _ _)
  have ho := h₃.eq_of_lt_of_lt (offset_lt C D a) (offset_lt C D b)
  apply Fin.ext
  unfold offset at ho
  split at ho <;> omega

/-- Equal orbit representatives related by exchanging endpoints must
both represent the diameter of a single even cycle. -/
private theorem opposite_phase (C : Cycles σ) (a b : Fin (slots C C)) (k : ℕ)
    (h₁ : (σ ^ k) C.out = (σ ^ offset C C b.val) C.out)
    (h₂ : (σ ^ k) ((σ ^ offset C C a.val) C.out) = C.out) :
    a = b := by
  rw [← Equiv.Perm.mul_apply, ← pow_add] at h₂
  have h := ((phase_eq_iff C).mp h₁).symm.add_right (offset C C a.val)
  have hd := Nat.modEq_zero_iff_dvd.mp
    (h.trans (Nat.modEq_zero_iff_dvd.mpr ((phase_zero_iff C).mp h₂)))
  have ha := a.isLt
  have hb := b.isLt
  simp only [slots, offset, lt_self_iff_false, ↓reduceIte] at hd ha hb
  have hl := Nat.le_of_dvd (by omega) hd
  apply Fin.ext
  omega

theorem slotOrbit_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (slotOrbit σ) := by
  rintro ⟨⟨C, D⟩, a⟩ ⟨⟨C', D'⟩, b⟩ h
  obtain ⟨k, h⟩ := (pairClass_eq_iff (σ := σ) (slot_ne C D a) (slot_ne C' D' b)).mp h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have hc : C = C' := by simpa using congrArg (classOf σ) h₁
    have hd : D = D' := by simpa using congrArg (classOf σ) h₂
    subst C' D'
    rw [same_phase C D a b k h₁ h₂]
  · have hc : C = D' := by simpa using congrArg (classOf σ) h₁
    have hd : D = C' := by simpa using congrArg (classOf σ) h₂
    subst C' D'
    have hcd := le_antisymm (slot_le C D a) (slot_le D C b)
    subst D
    rw [opposite_phase C a b k h₁ h₂]

/-- Each unordered orbit occurs exactly once in the phase enumeration. -/
def slotEquiv (σ : Equiv.Perm (Fin n)) : Slot σ ≃ PairOrbit σ :=
  Equiv.ofBijective _ ⟨slotOrbit_injective σ, slotOrbit_surjective σ⟩

theorem card_pairOrbits_slots (σ : Equiv.Perm (Fin n)) :
    Nat.card (PairOrbit σ) = ∑ C : Cycles σ, ∑ D : Cycles σ, slots C D := by
  rw [Nat.card_congr (slotEquiv σ).symm, Nat.card_sigma]
  simp only [Nat.card_fin, Fintype.sum_prod_type]

end
end GraphCounting.Wilf
