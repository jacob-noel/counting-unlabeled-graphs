module

public import GraphCounting.Wilf.DegreeBounded

/-! # Replacing the two colors by private leaves

The old vertices are exactly the nonleaves. Restricting an isomorphism
to them recovers the underlying isomorphism. Subtracting the degree in
this induced graph from the original degree then recovers each color.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Bounded

open Finset
open scoped Classical

variable {n k : ℕ} {G H : SimpleGraph (Fin n)} {c d : Fin n → Bool}

def leaves (b : Bool) : ℕ := if b then 3 else 2

abbrev Nodes (c : Fin n → Bool) := Fin n ⊕ (Σ i, Fin (leaves (c i)))

def attached (c : Fin n → Bool) (G : SimpleGraph (Fin n)) : SimpleGraph (Nodes c) where
  Adj
    | .inl i, .inl j => G.Adj i j
    | .inl i, .inr v => i = v.1
    | .inr v, .inl i => i = v.1
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (i|v) (j|w) h
    · exact h.symm
    all_goals exact h
  loopless := by
    constructor
    rintro (i|v) h
    · exact G.loopless.irrefl i h
    · exact h

private theorem degree_sum {V : Type} [Fintype V] (K : SimpleGraph V) (v : V) :
    K.degree v = ∑ w, if K.Adj v w then 1 else 0 := by
  rw [sum_boole, Nat.cast_id, ← Fintype.card_subtype (K.Adj v)]
  exact (K.card_neighborSet_eq_degree v).symm

private theorem indicator {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) :
    (if p then 1 else 0 : ℕ) = if q then 1 else 0 := by
  by_cases h : p <;> simp [h, ← e]

theorem at_root (i : Fin n) :
    (attached c G).degree (.inl i) = G.degree i + leaves (c i) := by
  rw [degree_sum, Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · exact (degree_sum G i).symm
  · refine Eq.trans (b := ∑ j : Fin n, ∑ _ : Fin (leaves (c j)), if i = j then 1 else 0)
      (sum_congr rfl fun j _ => sum_congr rfl fun _ _ => indicator Iff.rfl) ?_
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq]

theorem at_leaf (v) : (attached c G).degree (.inr v) = 1 := by
  rw [degree_sum, Fintype.sum_sum_type]
  refine Eq.trans (b := (∑ j : Fin n, if j = v.1 then 1 else 0) +
    (∑ _ : Σ i, Fin (leaves (c i)), if False then 1 else 0))
    (congrArg₂ (· + ·) (sum_congr rfl fun _ _ => indicator Iff.rfl)
      (sum_congr rfl fun _ _ => indicator Iff.rfl)) ?_
  simp

def encode (G : SimpleGraph (Fin n)) := attached (paint G) (transform (paint G) G)

theorem encode_bound (h : ∀ v, min (G.degree v) (n-1-G.degree v) ≤ k) :
    ∀ i, (encode G).degree i ≤ 3*k+3 := by
  rintro (i|v)
  · rw [encode,at_root]
    exact Nat.add_le_add (degree_bound h _) (by unfold leaves; split <;> decide)
  · rw [encode,at_leaf]; omega


private theorem sends_root (e : attached c G ≃g attached d H) (i : Fin n) :
    ∃ j : Fin n, e (.inl i) = .inl j := by
  have eq := e.degree_eq (.inl i)
  cases h : e (.inl i) with
  | inl j => exact ⟨j,rfl⟩
  | inr v =>
    rw [h,at_leaf,at_root] at eq
    unfold leaves at eq
    split at eq <;> omega

theorem restrict (e : attached c G ≃g attached d H) :
    ∃ f : G ≃g H, ∀ i, d (f i) = c i := by
  choose f hf using sends_root e
  have inj : Function.Injective f := by
    intro i j h
    apply Sum.inl.inj (β := Σ i, Fin (leaves (c i)))
    apply e.injective
    rw [hf,hf,h]
  let perm := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let iso : G ≃g H := {
    toEquiv := perm
    map_rel_iff' := by
      intro i j
      change (attached d H).Adj (.inl (f i)) (.inl (f j)) ↔
        (attached c G).Adj (.inl i) (.inl j)
      rw [← hf, ← hf, e.map_adj_iff] }
  refine ⟨iso, fun i => ?_⟩
  have eq := e.degree_eq (.inl i)
  rw [hf,at_root,at_root] at eq
  change H.degree (iso i) + leaves (d (iso i)) = _ at eq
  rw [iso.degree_eq] at eq
  exact (show Function.Injective leaves by decide) (Nat.add_left_cancel eq)

def extend (e : G ≃g H) (same : ∀ i, d (e i) = c i) : attached c G ≃g attached d H where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.sigmaCongr e.toEquiv fun i =>
    finCongr (congrArg leaves (same i).symm))
  map_rel_iff' := by
    rintro (i|⟨i,u⟩) (j|⟨j,v⟩)
    · exact e.map_adj_iff
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · exact Iff.rfl

theorem encode_iff : Nonempty (G ≃g H) ↔ Nonempty (encode G ≃g encode H) := by
  rw [colored_iff]
  exact ⟨fun ⟨e,h⟩ => ⟨extend e h⟩,fun ⟨e⟩ => restrict e⟩

end GraphCounting.Wilf.Degrees.Bounded
