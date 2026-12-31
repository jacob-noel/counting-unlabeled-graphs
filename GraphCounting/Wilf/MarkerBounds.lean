module

public import GraphCounting.Wilf.MarkerWeights

/-! # Coordinate bounds for the joint census -/

@[expose] public section

namespace GraphCounting.Wilf.Markers

theorem cross_le {s t : Multiset ℕ} (hs : ∀ x ∈ s, 2 ≤ x) (ht : ∀ x ∈ t, 2 ≤ x) :
    cross s t ≤ s.sum * t.sum := by
  have card : s.card ≤ s.sum := by have := two_mul_card_le hs; omega
  apply le_trans _ (Nat.mul_le_mul_right t.sum card)
  have bound := Multiset.sum_le_card_nsmul (s.map fun x => gcdSum x t) t.sum
  have h : ∀ x ∈ s.map (fun x => gcdSum x t), x ≤ t.sum := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact gcdSum_le a ht
  simpa [cross] using bound h

theorem cross_bound {s t : Multiset ℕ} {B : ℕ} (hs : s.sum ≤ B) (ht : t.sum ≤ B)
    (h : ∀ x ∈ s, 2 ≤ x) (g : ∀ y ∈ t, 2 ≤ y) : cross s t ≤ B^2 := by
  rw [sq]
  exact (cross_le h g).trans (Nat.mul_le_mul hs ht)

theorem G_bound {s : Multiset ℕ} {B : ℕ} (hs : s.sum ≤ B) (h : ∀ x ∈ s, 2 ≤ x) :
    G s ≤ B^2 := by
  have hc := two_mul_card_le h
  rw [sq]
  exact (Nat.le_add_right (G s) (H s)).trans
    ((E_le h).trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hs (by omega))))

end GraphCounting.Wilf.Markers
