module

public import GraphCounting.Wilf.LocalDivisionGraph

/-! # Reading one local carry in the graph network

A row node specifies a type and a partial tuple. A column node specifies a
tuple and a partial list of multiplicities. The number of letters is also
a bound on the absolute carry, so each copy needs just one more index.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Finset

abbrev Address (n : ℕ) (β : Type) :=
  (Shape n × List β) ⊕ (Tuple n β × List (Fin (n+1)))

variable {n : ℕ} {β A R : Type}

/-- A prefix must have a completion, unless it is the empty root. -/
def valid (hn : 0 < n) : Address n β → Prop :=
  Sum.elim (fun p => (rowWords n β).valid p.1 p.2)
    (fun p => (columnWords hn β).valid p.1 p.2)

namespace Factors

variable [CommRing A] [Fintype β] [DecidableEq β] (F : Factors n β A)
  (hn : 0 < n) (hL : (n.factorial : A) = 0) (palette : F.HasColors)

/-- The branch tag selects a row or a column. -/
def address : (F.stage hn hL palette).Node → Address n β :=
  Sum.map ((rowWords n β).tree F.row_sum).label
    ((columnWords hn β).tree (F.column_sum hn hL palette)).label

theorem address_unique : Function.Injective (F.address hn hL palette) := by
  exact Sum.map_injective.mpr ⟨((rowWords n β).tree F.row_sum).unique,
    ((columnWords hn β).tree (F.column_sum hn hL palette)).unique⟩

theorem address_image (z : Address n β) :
    z ∈ Set.range (F.address hn hL palette) ↔ valid hn z := by
  let P := (rowWords n β).tree F.row_sum
  let Q := (columnWords hn β).tree (F.column_sum hn hL palette)
  change z ∈ Set.range (Sum.map P.label Q.label) ↔ _
  cases z with
  | inl p =>
    rw [show valid hn (.inl p) ↔ p ∈ Set.range P.label from (P.complete _ _).symm]
    constructor
    · rintro ⟨u,h⟩
      cases u with
      | inl v => exact ⟨v,Sum.inl.inj h⟩
      | inr v => cases h
    · rintro ⟨v,rfl⟩
      exact ⟨.inl v,rfl⟩
  | inr p =>
    rw [show valid hn (.inr p) ↔ p ∈ Set.range Q.label from (Q.complete _ _).symm]
    constructor
    · rintro ⟨u,h⟩
      cases u with
      | inl v => cases h
      | inr v => exact ⟨v,Sum.inr.inj h⟩
    · rintro ⟨v,rfl⟩
      exact ⟨.inr v,rfl⟩

/-- Joining reverses the sign of the excess. -/
def numerator (r : A → ℤ) : Address n β → ℤ :=
  Sum.elim ((rowWords n β).difference F.cell r)
    (fun p => -(columnWords hn β).difference F.cell r p)

theorem excess_address (r : A → ℤ) (hr : r 0 = 0) (v : (F.stage hn hL palette).Node) :
    (F.stage hn hL palette).excess r v = F.numerator hn r (F.address hn hL palette v) := by
  let P := (rowWords n β).tree F.row_sum
  let Q := (columnWords hn β).tree (F.column_sum hn hL palette)
  change P.stage.Node ⊕ Q.stage.Node at v
  change (P.stage.connect Q.stage.reverse).excess r v = _
  cases v with
  | inl p => exact (Stage.excess_left P.stage Q.stage.reverse r p).trans (P.excess r hr p)
  | inr q =>
    exact (Stage.excess_right P.stage Q.stage.reverse r q).trans
      ((Q.stage.excess_reverse r q).trans (congrArg Neg.neg (Q.excess r hr q)))

/-- This bound holds for every supplied address, including malformed ones. -/
theorem numerator_bound {r : A → ℤ} {L : ℕ} (hr : ∀ a, 0 ≤ r a ∧ r a ≤ L)
    (z : Address n β) :
    |F.numerator hn r z| ≤ (↑(max (Fintype.card β) (n+1)) : ℤ) * (L : ℤ) := by
  let m := max (Fintype.card β) (n+1)
  have left : (Fintype.card β : ℤ) * L ≤ (m : ℤ) * L :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_max_left _ _)) (Int.natCast_nonneg _)
  have right : (↑(n+1 : ℕ) : ℤ) * L ≤ (m : ℤ) * L :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_max_right _ _)) (Int.natCast_nonneg _)
  have one : (L : ℤ) ≤ (m : ℤ) * L := by
    simpa using Int.mul_le_mul_of_nonneg_right
      (show (1 : ℤ) ≤ m from Int.ofNat_le.mpr ((Nat.succ_pos n).trans_le (le_max_right _ _)))
      (Int.natCast_nonneg L)
  cases z with
  | inl p =>
    have h := (rowWords n β).difference_bound F.cell hr p
    change |(rowWords n β).difference F.cell r p| ≤ (m : ℤ) * L
    rw [abs_le]
    omega
  | inr p =>
    have h := (columnWords hn β).difference_bound F.cell hr p
    rw [Fintype.card_fin] at h
    change |-(columnWords hn β).difference F.cell r p| ≤ (m : ℤ) * L
    rw [abs_neg, abs_le]
    omega

variable [CommRing R] (ρ : R →+ ZMod n.factorial) (one : ρ 1 = 1) (extract : A →+ R)
  (fixed : ∀ s, extract (F.determinant s) = Membership.fixedGraphs s.val)

def localCarry (p : Address n β) : ℤ :=
  F.numerator hn (fun a => (ρ (extract a)).val) p / n.factorial

theorem network_carry (v : (F.stage hn hL palette).Node) :
    (F.network hn hL palette ρ one extract fixed).carry v =
      F.localCarry hn ρ extract (F.address hn hL palette v) := by
  unfold Network.carry network
  erw [Stage.network_excess, F.excess_address hn hL palette _ (by simp)]
  rfl

theorem localCarry_bound (p : Address n β) :
    (F.localCarry hn ρ extract p).natAbs ≤ max (Fintype.card β) (n+1) := by
  let : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
  have h := F.numerator_bound hn (L := n.factorial)
    (r := fun a => (ρ (extract a)).val)
    (fun a => ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (ZMod.val_lt _).le⟩) p
  have hp : (0 : ℤ) < n.factorial := Int.ofNat_lt.mpr (Nat.factorial_pos n)
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, abs_le, localCarry, Int.le_ediv_iff_mul_le hp, Int.ediv_le_iff_le_mul hp,
    neg_mul]
  exact ⟨(abs_le.mp h).1, (abs_le.mp h).2.trans_lt (lt_add_of_pos_right _ hp)⟩

/-- The last field is bounded by the larger of the grid and multiplicity
alphabets. A zero carry has no valid value of this field. -/
def copyAddress (c : (F.network hn hL palette ρ one extract fixed).Copy) :
    Address n β × Fin (max (Fintype.card β) (n+1)) :=
  (F.address hn hL palette c.1, ⟨c.2.val, by
    apply c.2.isLt.trans_le
    erw [F.network_carry hn hL palette ρ one extract fixed]
    exact F.localCarry_bound hn ρ extract _⟩)

theorem copy_unique :
    Function.Injective (F.copyAddress hn hL palette ρ one extract fixed) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  have eq : i = j := F.address_unique hn hL palette (Prod.mk.inj e).1
  subst j
  have hk : k.val = l.val := congrArg (@Fin.val (max (Fintype.card β) (n+1))) (Prod.mk.inj e).2
  exact congrArg (Sigma.mk i) (Fin.ext hk)

theorem copy_image (z : Address n β × Fin (max (Fintype.card β) (n+1))) :
    z ∈ Set.range (F.copyAddress hn hL palette ρ one extract fixed) ↔
      valid hn z.1 ∧ z.2.val < (F.localCarry hn ρ extract z.1).natAbs := by
  constructor
  · rintro ⟨c,rfl⟩
    refine ⟨(F.address_image hn hL palette _).mp ⟨c.1,rfl⟩,?_⟩
    exact c.2.isLt.trans_eq (congrArg Int.natAbs (F.network_carry hn hL palette ρ one extract fixed c.1))
  · rintro ⟨ok,h⟩
    obtain ⟨i,hi⟩ := (F.address_image hn hL palette _).mpr ok
    let G := F.network hn hL palette ρ one extract fixed
    have le : z.2.val < (G.carry i).natAbs := by
      rw [F.network_carry hn hL palette ρ one extract fixed, hi]
      exact h
    exact ⟨⟨i,⟨z.2.val,le⟩⟩,Prod.ext hi (Fin.ext rfl)⟩

theorem copy_sign (c : (F.network hn hL palette ρ one extract fixed).Copy) :
    (F.network hn hL palette ρ one extract fixed).sign c =
      (F.localCarry hn ρ extract (F.copyAddress hn hL palette ρ one extract fixed c).1).sign :=
  congrArg Int.sign (F.network_carry hn hL palette ρ one extract fixed c.1)

end Factors

end GraphCounting.Wilf.LocalDivision.Unrestricted
