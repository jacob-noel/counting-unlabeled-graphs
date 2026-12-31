module

public import GraphCounting.Wilf.DiagonalCanonical

/-! # The factorial multiplicity in Theorem 6.1

Forgetting signs and stripping the exterior marks is inverse to placing
the decorated tiles on a prescribed pair of paths. The two paths together
give the ordered list of all 2m vertices.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Drawing Tiles
open scoped Classical

variable {V α : Type} [Fintype V] [DecidableEq V] {m : ℕ}
  (e : Listing V m) (B : Square m (Tile α))

theorem count_cells (P : Tile α → Prop) :
    num (draw e B).label (carrying P) = num (fun p : Point m => B p.1 p.2) P := by
  let edge (p : Point m) := pair (e (false,p.1)) (e (true,p.2)) (by simp)
  have mem (p : Point m) : carrying P ((draw e B).label (edge p)) ↔ P (B p.1 p.2) := by
    simp [edge,write,carrying]
  symm
  apply card_bij (fun p _ => edge p)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem p).mpr (mem_filter.mp hp).2⟩
  · intro p _ q _ eq
    rcases pair_eq.mp eq with ⟨a,b⟩|⟨a,_⟩
    · exact Prod.ext (Prod.mk.inj (e.injective a)).2 (Prod.mk.inj (e.injective b)).2
    · simp at a
  · intro s hs
    obtain ⟨x,y,h,rfl⟩ := pair_cases s
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective y
    have chk := (mem_filter.mp hs).2
    rw [edge_pair,edge_at] at chk
    cases a <;> cases b
    · simp only [write,ite_true] at chk
      split_ifs at chk <;> contradiction
    · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,chk⟩,rfl⟩
    · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,chk⟩,pair_symm _ _ h.symm⟩
    · simp only [write,ite_true] at chk
      split_ifs at chk <;> contradiction

theorem sides_draw (s : Fin 4) :
    num (draw e B).label (carrying (fun t => t.sides s = true)) = (sideSet B s).card := by
  rw [count_cells,num,sideSet]
  apply congrArg Finset.card
  ext p
  simp

theorem tally_draw (A : Square m α) (L : Test α) :
    num (draw e (decorate A)).label (carrying fun t => inspect L t = true) =
      Windows.population 0 L A := by
  rw [count_cells,num,Windows.population]
  apply congrArg Finset.card
  ext p
  simp [inspect]
  rfl

theorem num_zero {ι β : Type} [Fintype ι] (f : ι → β) (P : β → Prop) :
    num f P = 0 ↔ ∀ i, ¬ P (f i) := by
  rw [num,card_filter_eq_zero_iff]
  simp

theorem site_draw (A : Square m α) (R : Rules α) :
    num (draw e (decorate A)).label (carrying fun t => ¬site R t) = 0 ↔
      ∀ i j, R.site (boundary 0 i) (boundary 0 j) (A i j) := by
  rw [count_cells,num_zero]
  simp [site]
  rfl

variable [Nonempty α]

omit [Fintype V] in
theorem complete_draw (R : Rules α) :
    (draw e B).complete R ↔ adjacent (vertical R) (horizontal R) B := by
  have o := order_draw e B
  constructor
  · intro h
    constructor
    · intro i k j eq
      have pass := h ((e (false,i), e (false,k)), e (true,j))
        ⟨(o.arrow _ _ _).mpr eq, by simp [o.axis]⟩
      simp [Drawing.pass,o.axis,compareData] at pass
      exact pass.2
    · intro i k j eq
      have pass := h ((e (true,k), e (true,j)), e (false,i))
        ⟨(o.arrow _ _ _).mpr eq, by simp [o.axis]⟩
      simp only [Drawing.pass,o.axis,compareData,ite_true] at pass
      rw [Drawing.get_symm _ (e (true,k)),Drawing.get_symm _ (e (true,j)),get_at,get_at] at pass
      exact pass.2
  · rintro ⟨ver,hor⟩ ⟨⟨x,y⟩,z⟩ ⟨(arr : (draw e B).Arrow x y),other⟩
    obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,k⟩,rfl⟩ := e.surjective y
    obtain ⟨⟨c,j⟩,rfl⟩ := e.surjective z
    have ab : a = b := by
      rw [Arrow,edge_at,color_at] at arr
      by_contra h
      simp [write,h] at arr
      split at arr <;> contradiction
    subst b
    rw [o.arrow] at arr
    simp only [o.axis] at other
    cases a <;> cases c
    · contradiction
    · simp [Drawing.pass,o.axis,compareData]
      exact ⟨down _ _ _ (by omega),ver i k j arr⟩
    · simp only [Drawing.pass,o.axis,compareData,ite_true]
      rw [Drawing.get_symm _ (e (true,i)),Drawing.get_symm _ (e (true,k)),get_at,get_at]
      exact ⟨right _ _ _ (by omega),hor j i k arr⟩
    · contradiction

def Valid (m : ℕ) (R : Rules α) (L W : Test α) (ℓ b : ℕ) (d : Drawing V α) : Prop :=
  d.Tests m ∧ d.complete R ∧
  num d.label (carrying fun t => ¬site R t) = 0 ∧
  (∑ s, num d.label (carrying fun t => t.sides s = true)) = 4*m ∧
  num d.label (carrying fun t => inspect L t = true) = ℓ ∧
  num d.label (carrying fun t => inspect W t = true) = b

variable {R : Rules α} {L W : Test α} {ℓ b : ℕ}

theorem valid_iff (odd : m = 2*(m/2)+1) (A : Square m α) :
    Valid m R L W ℓ b (draw e (decorate A)) ↔ Good R L W ℓ b A := by
  simp only [Valid, and_iff_right (tests_draw e (decorate A) odd),complete_draw,adjacent_decorate,
    site_draw,sides_draw,tally_draw,side_decorate (show m > 0 by omega),Good]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,true_and]
  exact ⟨fun h => ⟨⟨h.2.1,h.1.1,h.1.2⟩,h.2.2⟩,
    fun h => ⟨⟨h.1.vertical,h.1.horizontal⟩,h.1.site,h.2⟩⟩

theorem validEquiv (odd : m = 2*(m/2)+1) (R : Rules α) (L W : Test α) (ℓ b : ℕ) :
    Nonempty ((Listing V m × {A : Square m α // Good R L W ℓ b A}) ≃
      {d : Drawing V α // Valid m R L W ℓ b d}) := by
  let f (p : Listing V m × {A : Square m α // Good R L W ℓ b A}) :
      {d : Drawing V α // Valid m R L W ℓ b d} :=
    ⟨draw p.1 (decorate p.2.val),(valid_iff p.1 odd _).mpr p.2.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨e,A⟩ ⟨e',B⟩ eq
    have same : draw e (decorate A.val) = draw e' (decorate B.val) := congrArg Subtype.val eq
    have ord := order_draw e (decorate A.val)
    rw [same] at ord
    have he := ord.unique (order_draw _ _)
    subst e'
    refine Prod.ext rfl (Subtype.ext ?_)
    funext i j
    have read := congrArg (fun d => Drawing.get d (e (false,i)) (e (true,j))) same
    exact congrArg (fun z : Data α => z.2.symbol) (by simpa only [get_at] using read :
      (sign i j,decorate A.val i j) = (sign i j,decorate B.val i j))
  · rintro ⟨d,h⟩
    obtain ⟨e,o⟩ := h.1.order odd h.2.1
    obtain ⟨B,rfl⟩ : ∃ B, d = draw e B := ⟨_,Tests.restore h.1 odd h.2.1 o⟩
    have adj := (complete_draw e B R).mp h.2.1
    have total := h.2.2.2.1
    simp only [sides_draw] at total
    have can := forced (by omega) adj total
    have eq : draw e (decorate (bare B)) = draw e B := congrArg _ can.symm
    have good : Good R L W ℓ b (bare B) := (valid_iff e odd _).mp (eq.symm ▸ h)
    exact ⟨(e,⟨bare B,good⟩),Subtype.ext eq⟩

theorem valid_count (odd : m = 2*(m/2)+1) (R : Rules α) (L W : Test α) (ℓ b : ℕ) :
    Nat.card {d : Drawing (Fin (2*m)) α // Valid m R L W ℓ b d} =
      (2*m).factorial * Nat.card {A : Square m α // Good R L W ℓ b A} := by
  obtain ⟨eq⟩ := validEquiv (V := Fin (2*m)) odd R L W ℓ b
  let e : Listing (Fin (2*m)) m := Fintype.equivOfCardEq (by simp)
  rw [← Nat.card_congr eq,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_equiv e]
  simp

end GraphCounting.Wilf.Diagonal
