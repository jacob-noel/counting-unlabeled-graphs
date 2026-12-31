module

public import GraphCounting.Wilf.InsertionStripOrbits

/-! # The exceptional single positions in §11.4

A singleton orbit is either the pair of a transposition or a pair of
fixed points. Among the latter, two different full blocks always give
a strip position. Thus only short blocks and pairs internal to one block
need to be counted separately.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

def tailPoint (side : Cycles σ → Bool) (b : Bool) (a : ℕ)
    (i : Fin ((points side b).card % a)) :=
  (points side b).orderEmbOfFin rfl
    ⟨a*((points side b).card/a) + i.val, by
      have := Nat.div_add_mod (points side b).card a
      omega⟩

def short (side : Cycles σ → Bool) (a : ℕ) :=
  (univ.image (tailPoint side false a)) ∪ (univ.image (tailPoint side true a))

theorem short_card (side : Cycles σ → Bool) (ha : 0 < a) : (short side a).card ≤ 2*a := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, two_mul]
  exact Nat.add_le_add (Nat.mod_lt _ ha).le (Nat.mod_lt _ ha).le

private theorem row_or_short (side : Cycles σ → Bool) (ha : 0 < a) (v : Fin n)
    (hv : σ v = v) :
    (∃ B : Block side a, ∃ i, vertex B i = v) ∨ v ∈ short side a := by
  let b := side (classOf σ v)
  have mem : v ∈ points side b := mem_filter.mpr ⟨mem_univ _,hv,rfl⟩
  obtain ⟨j,hj⟩ := ((points side b).orderIsoOfFin rfl).surjective ⟨v,mem⟩
  have e : (points side b).orderEmbOfFin rfl j = v := congrArg Subtype.val hj
  by_cases small : j.val / a < (points side b).card / a
  · left
    refine ⟨⟨b,⟨j.val/a,small⟩⟩,⟨j.val%a,Nat.mod_lt _ ha⟩, ?_⟩
    exact (congrArg ((points side b).orderEmbOfFin rfl)
      (Fin.ext (Nat.div_add_mod j.val a))).trans e
  · right
    have same : j.val / a = (points side b).card / a :=
      le_antisymm (Nat.div_le_div_right j.isLt.le) (Nat.le_of_not_gt small)
    have rep := Nat.div_add_mod j.val a
    rw [same] at rep
    have le : j.val % a < (points side b).card % a := by
      have := Nat.div_add_mod (points side b).card a
      omega
    have tail : v ∈ univ.image (tailPoint side b a) :=
      mem_image.mpr ⟨⟨j.val%a,le⟩,mem_univ _,
        (congrArg ((points side b).orderEmbOfFin rfl) (Fin.ext rep)).trans e⟩
    cases hb : b <;> rw [hb] at tail
    · exact mem_union_left _ tail
    · exact mem_union_right _ tail

def peers (side : Cycles σ → Bool) (a : ℕ) (v : Fin n) :=
  univ.filter fun w => ∃ B : Block side a, ∃ i j, vertex B i = v ∧ vertex B j = w

theorem peers_card (side : Cycles σ → Bool) (a : ℕ) (v : Fin n) :
    (peers side a v).card ≤ a := by
  by_cases row : ∃ B : Block side a, ∃ i, vertex B i = v
  · obtain ⟨B,i,rfl⟩ := row
    have sub : peers side a (vertex B i) ⊆ univ.image (vertex B) := by
      intro w hw
      obtain ⟨D,j,k,eq,rfl⟩ := (mem_filter.mp hw).2
      have hd : (D,j) = (B,i) := inject_row (congrArg (classOf σ) eq)
      cases hd
      exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · have empty : peers side a v = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨B,i,_,e,_⟩ := (mem_filter.mp hw).2
      exact row ⟨B,i,e⟩
    simp [empty]

private theorem blocks (B D : Block side a) (i j : Fin a) :
    B = D ∨ (∃ v : Column B, v.val = vertex D j) ∨ (∃ v : Column D, v.val = vertex B i) := by
  rcases B with ⟨b,x⟩
  rcases D with ⟨d,y⟩
  have hb := on_side (side := side) ⟨b,x⟩ i
  have hd := on_side (side := side) ⟨d,y⟩ j
  rcases lt_trichotomy b d with h | rfl | h
  · exact .inr (.inl ⟨⟨_,hd.1,.inl (h.trans_eq hd.2.symm)⟩,rfl⟩)
  · have earlier (p q : Fin ((points side b).card / a)) (hp : p < q) (k l : Fin a) :
        vertex (side := side) ⟨b,p⟩ k < vertex ⟨b,q⟩ l := by
      apply ((points side b).orderEmbOfFin rfl).strictMono
      change a*p.val + k.val < a*q.val + l.val
      have le := Nat.mul_le_mul_left a hp
      rw [Nat.mul_succ] at le
      omega
    rcases lt_trichotomy x y with lt | rfl | gt
    · exact .inr (.inl ⟨⟨_,hd.1,.inr ⟨hd.2.symm,fun k => earlier x y lt k j⟩⟩,rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨⟨_,hb.1,.inr ⟨hb.2.symm,fun k => earlier y x gt k i⟩⟩,rfl⟩)
  · exact .inr (.inr ⟨⟨_,hb.1,.inl (h.trans_eq hb.2.symm)⟩,rfl⟩)

private theorem one_pair {v w : Fin n} (ne : v ≠ w) (h : size (pairClass σ v w ne) = 1) :
    σ v = v ∧ σ w = w ∨ σ v = w ∧ σ w = v := by
  rw [size_card] at h
  let G := orbitGraph (pairClass σ v w ne)
  have e : G.Adj v w := ⟨ne,rfl⟩
  have e' : G.Adj (σ v) (σ w) := (orbitGraph_fixed _ _ _).mpr e
  obtain ⟨p,hp⟩ := card_eq_one.mp h
  have m : s(v,w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e
  have m' : s(σ v,σ w) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e'
  rw [show G.edgeFinset = {p} from hp, mem_singleton] at m m'
  exact Sym2.eq_iff.mp (m'.trans m.symm)

private def partner (side : Cycles σ → Bool) (a : ℕ) (v : Fin n) :=
  insert (σ v) (peers side a v ∪ short side a)

private def candidate (σ : Equiv.Perm (Fin n)) (v w : Fin n) :=
  if h : v ≠ w then some (pairClass σ v w h) else none

private theorem covered (ha : 0 < a) (o : Outside side a) (h : size o.val = 1) :
    some o.val ∈ univ.biUnion (fun v => (partner side a v).image (candidate σ v)) := by
  obtain ⟨u,ho⟩ := Quotient.exists_rep o.val
  rcases u with ⟨⟨v,w⟩,ne⟩
  change v ≠ w at ne
  change pairClass σ v w ne = o.val at ho
  have forward (hw : w ∈ partner side a v) :
      some o.val ∈ univ.biUnion (fun v => (partner side a v).image (candidate σ v)) :=
    mem_biUnion.mpr ⟨v,mem_univ _,mem_image.mpr ⟨w,hw,by simp [candidate,ne,ho]⟩⟩
  rw [← ho] at h
  rcases one_pair ne h with ⟨hv,hw⟩ | ⟨hv,_⟩
  · rcases row_or_short side ha w hw with ⟨D,j,rfl⟩ | shortW
    · rcases row_or_short side ha v hv with ⟨B,i,rfl⟩ | shortV
      · rcases blocks B D i j with rfl | ⟨col,e⟩ | ⟨col,e⟩
        · exact forward (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr
            ⟨mem_univ _, B,i,j,rfl,rfl⟩)))
        · exfalso
          apply o.property
          refine ⟨(⟨B,col⟩,i), ?_⟩
          rw [← ho]
          exact (pairClass_eq_iff _ _).mpr ⟨0,.inl ⟨rfl,e⟩⟩
        · exfalso
          apply o.property
          refine ⟨(⟨D,col⟩,j), ?_⟩
          rw [← ho]
          exact (pairClass_eq_iff _ _).mpr ⟨0,.inr ⟨rfl,e⟩⟩
      · refine mem_biUnion.mpr ⟨vertex D j,mem_univ _,mem_image.mpr ⟨v,
          mem_insert_of_mem (mem_union_right _ shortV),?_⟩⟩
        rw [candidate, dite_eq_left (Ne.symm ne), ← pairClass_swap σ _ _ ne, ho]
    · exact forward (mem_insert_of_mem (mem_union_right _ shortW))
  · exact forward (mem_insert.mpr (.inl hv.symm))

/-- At most 4na individual positions pay the unrestricted factor. -/
theorem singles (side : Cycles σ → Bool) (ha : 0 < a) :
    #{o : Outside side a | size o.val = 1} ≤ 4*n*a := by
  let all := univ.biUnion (fun v => (partner side a v).image (candidate σ v))
  have le : all.card ≤ 4*n*a := by
    calc
      _ ≤ ∑ v, ((partner side a v).image (candidate σ v)).card := card_biUnion_le
      _ ≤ ∑ _ : Fin n, 4*a := by
        refine sum_le_sum fun v _ => card_image_le.trans ?_
        refine (card_insert_le _ _).trans ?_
        have := (card_union_le _ _).trans (Nat.add_le_add (peers_card side a v)
          (short_card side ha))
        omega
      _ = 4*n*a := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
        mul_comm n 4]
  refine le_trans (card_le_card_of_injOn (fun o => some o.val) ?_ ?_) le
  · exact fun o h => covered ha o (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Subtype.ext (Option.some.inj h)

end GraphCounting.Wilf.Insertion.Strip
