module

public import GraphCounting.Wilf.LayerMass

/-! # Labellings and classes of parts

A labelled part goes into the multiset of its label. Conversely, every
decomposition of the forced population assigns exactly one label to each
part because the population has no repetitions. The equivalence also
identifies a union of classes with the corresponding test on labels.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

variable {n x : ℕ} {ι : Type} {i : ι}

/-- Each forced part can be a nontrivial cycle length. -/
theorem allParts_large (hx : x ∈ allParts n) : 2 ≤ x := by
  have pos (h : 0 < x.primeFactors.card) : 2 ≤ x := by
    obtain ⟨p, hp⟩ := card_pos.mp h
    obtain ⟨prime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact prime.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  simp only [allParts, Multiset.mem_add] at hx
  rcases hx with ((hl | ha) | he) | ht
  · exact ((mem_lower n x).mp hl).1.two_le
  · exact ((mem_active n x).mp ha).1.two_le
  · exact pos (by rw [layer_factor_count he]; decide)
  · exact pos (by rw [layer_factor_count ht]; decide)

/-- The labelling domain consists of actual numerical parts. -/
abbrev LayerPart (n : ℕ) := {p : ℕ // p ∈ allParts n}

/-- Collect parts with one specified label. -/
noncomputable def packLabel (label : LayerPart n → ι) (i : ι) : Multiset ℕ := by
  classical
  exact (allParts n).filter fun x => ∃ h : x ∈ allParts n, label ⟨x,h⟩ = i

variable {label : LayerPart n → ι}

theorem mem_packLabel :
    x ∈ packLabel label i ↔ ∃ h : x ∈ allParts n, label ⟨x,h⟩ = i := by
  classical
  simp only [packLabel, Multiset.mem_filter]
  exact and_iff_right_of_imp fun h => h.choose

theorem mem_packLabel_of_mem (hx : x ∈ allParts n) :
    x ∈ packLabel label i ↔ label ⟨x,hx⟩ = i := by
  rw [mem_packLabel]
  exact ⟨fun h => h.choose_spec, fun h => ⟨hx, h⟩⟩

theorem packLabel_large (hx : x ∈ packLabel label i) : 2 ≤ x :=
  allParts_large (mem_packLabel.mp hx).choose

theorem packLabel_nodup (label : LayerPart n → ι) (i : ι) : (packLabel label i).Nodup := by
  classical
  exact Multiset.nodup_of_le (Multiset.filter_le _ _) (allParts_nodup n)

theorem mem_sum_packLabel {I : Finset ι} :
    x ∈ ∑ i ∈ I, packLabel label i ↔ ∃ h : x ∈ allParts n, label ⟨x,h⟩ ∈ I := by
  rw [Multiset.mem_sum]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨hx, rfl⟩ := mem_packLabel.mp h
    exact ⟨hx, hi⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, h, mem_packLabel.mpr ⟨hx, rfl⟩⟩

theorem mem_sum_packLabel_of_mem (hx : x ∈ allParts n) {I : Finset ι} :
    x ∈ ∑ i ∈ I, packLabel label i ↔ label ⟨x,hx⟩ ∈ I := by
  rw [mem_sum_packLabel]
  exact ⟨fun h => h.choose_spec, fun h => ⟨hx, h⟩⟩

theorem sum_packLabel_nodup (label : LayerPart n → ι) (I : Finset ι) :
    (∑ i ∈ I, packLabel label i).Nodup := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi, Multiset.nodup_add]
    refine ⟨packLabel_nodup _ _, ih, Multiset.disjoint_left.mpr ?_⟩
    intro x hx h
    obtain ⟨hp, eq⟩ := mem_packLabel.mp hx
    exact hi (eq ▸ (mem_sum_packLabel_of_mem hp).mp h)

variable [Fintype ι]

@[simp] theorem sum_packLabel (label : LayerPart n → ι) :
    ∑ i, packLabel label i = allParts n := by
  rw [(sum_packLabel_nodup label univ).ext (allParts_nodup n)]
  intro x
  rw [mem_sum_packLabel]
  exact ⟨fun h => h.choose, fun h => ⟨h, mem_univ _⟩⟩

variable {f : ι → Multiset ℕ}

/-- Every part of a decomposition belongs to some class. -/
theorem exists_class (hf : ∑ i, f i = allParts n) (p : LayerPart n) :
    ∃ i, p.val ∈ f i := by
  have hp : p.val ∈ ∑ i, f i := by rw [hf]; exact p.property
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hp
  exact ⟨i, hi⟩

/-- Assign each part to its class in the decomposition. -/
noncomputable def unpackLabel (hf : ∑ i, f i = allParts n) (p : LayerPart n) : ι :=
  (exists_class hf p).choose

theorem mem_unpackLabel (hf : ∑ i, f i = allParts n) (p : LayerPart n) :
    p.val ∈ f (unpackLabel hf p) := (exists_class hf p).choose_spec

@[simp] theorem unpack_packLabel (label : LayerPart n → ι) :
    unpackLabel (sum_packLabel label) = label := by
  funext p
  exact ((mem_packLabel_of_mem p.property).mp (mem_unpackLabel (sum_packLabel label) p)).symm

/-- Every recovered class is contained in the original. Since their
sums coincide, there is no residual part in any class. -/
@[simp] theorem pack_unpackLabel (hf : ∑ i, f i = allParts n) :
    packLabel (unpackLabel hf) = f := by
  have le (i : ι) (_ : i ∈ univ) : packLabel (unpackLabel hf) i ≤ f i := by
    apply (Multiset.le_iff_subset (packLabel_nodup _ _)).mpr
    intro x hx
    obtain ⟨hp, rfl⟩ := mem_packLabel.mp hx
    exact mem_unpackLabel hf ⟨x, hp⟩
  have eq := (sum_eq_sum_iff_of_le le).mp ((sum_packLabel _).trans hf.symm)
  exact funext fun i => eq i (mem_univ i)

/-- All labellings are in bijection with the full decompositions into
classes, without a choice of order on the labels. -/
noncomputable def labellingEquiv (n : ℕ) (ι : Type) [Fintype ι] :
    (LayerPart n → ι) ≃ {f : ι → Multiset ℕ // ∑ i, f i = allParts n} where
  toFun label := ⟨packLabel label, sum_packLabel label⟩
  invFun f := unpackLabel f.property
  left_inv := unpack_packLabel
  right_inv f := Subtype.ext (pack_unpackLabel f.property)

theorem packLabel_injective (n : ℕ) (ι : Type) [Fintype ι] :
    Function.Injective (packLabel (n := n) (ι := ι)) := by
  intro a b h
  exact (labellingEquiv n ι).injective (Subtype.ext h)

theorem mem_class_iff (hf : ∑ i, f i = allParts n) (p : LayerPart n) :
    p.val ∈ f i ↔ unpackLabel hf p = i := by
  have h := mem_packLabel_of_mem (label := unpackLabel hf) (i := i) p.property
  rw [pack_unpackLabel] at h
  exact h

private theorem card_of_image {α β : Type} [Fintype α] [DecidableEq β]
    {g : α → β} (inj : Function.Injective g) (T : Finset β)
    (hit : ∀ b ∈ T, ∃ a, g a = b) : #{a | g a ∈ T} = T.card := by
  apply card_bij (fun a _ => g a)
  · exact fun a ha => (mem_filter.mp ha).2
  · exact fun _ _ _ _ e => inj e
  · intro b hb
    obtain ⟨a, rfl⟩ := hit b hb
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩

/-- Transport any finite collection of full decompositions to a count
of labellings. The collection may impose further joint conditions. -/
theorem card_packLabel [DecidableEq ι] (T : Finset (ι → Multiset ℕ))
    (h : ∀ f ∈ T, ∑ i, f i = allParts n) :
    #{label : LayerPart n → ι | packLabel label ∈ T} = T.card := by
  exact card_of_image (packLabel_injective n ι) T
    (fun f hf => ⟨unpackLabel (h f hf), pack_unpackLabel _⟩)

end GraphCounting.Wilf.PrimeSearch
