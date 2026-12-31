module

public import GraphCounting.Wilf.DiagonalCount
import Mathlib.Tactic.FinCases

/-! # Compiling the tests of §6 into the incidence vector of §5 -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Drawing Tiles Support Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

abbrev Canvas (V α : Type) := Assignment V (alphabet α)

variable {V α : Type}

def pt : V ≃ Cell V 1 := by
  apply Equiv.ofBijective (fun v => ⟨{v}, card_singleton _⟩)
  constructor
  · exact fun _ _ h => singleton_injective (congrArg Subtype.val h)
  · intro u
    obtain ⟨v,h⟩ := card_eq_one.mp u.property
    exact ⟨v,Subtype.ext h.symm⟩

def view (p : Canvas V α) : Drawing V α := ⟨fun v => p 1 (pt v),p 2⟩
def triples (p : Canvas V α) : Triples V → Face α := p 3

def assemble (d : Drawing V α) (f : Triples V → Face α) : Canvas V α
  | 0, _ => ()
  | 1, s => d.color (pt.symm s)
  | 2, s => d.label s
  | 3, s => f s

@[simp] theorem view_assemble (d : Drawing V α) (f : Triples V → Face α) :
    view (assemble d f) = d := by simp [view,assemble]; rfl

@[simp] theorem triples_assemble (d : Drawing V α) (f : Triples V → Face α) :
    triples (assemble d f) = f := rfl

@[simp] theorem assemble_view (p : Canvas V α) : assemble (view p) (triples p) = p := by
  funext j s
  fin_cases j
  · exact Subsingleton.elim (α := Unit) _ _
  · change p 1 (pt (pt.symm s)) = p 1 s
    simp
  · rfl
  · rfl

variable [Fintype V] [DecidableEq V] [Fintype α]
  {m ℓ b g : ℕ → ℕ}

abbrev Plan (α : Type) [Fintype α] := Recipe (alphabet α)

def tally (j : Fin 4) (hj : 0 < j) (P : alphabet α j → Prop)
    (hg : ComputableInPolyTime g encUnary encUnary) : Plan α :=
  .single (population (A := alphabet α) j hj (univ.filter P)) g hg

theorem tally_iff (j : Fin 4) (hj : 0 < j) (P : alphabet α j → Prop)
    (hg : ComputableInPolyTime g encUnary encUnary) (n : ℕ) (p : Canvas V α) :
    (tally j hj P hg).Holds n p ↔ num (p j) P = g n := by
  rw [tally, Recipe.holds_single, quantity_population]
  have eq : cells p j (univ.filter P) = univ.filter (fun s => P (p j s)) := by
    ext s
    simp
  rw [eq,num]

def matching (P : alphabet α 2 → Prop) : Plan α :=
  .single (overlap (A := alphabet α) (univ.filter P)) (fun _ => 0) (const 0)

theorem matching_iff (P : alphabet α 2 → Prop) (n : ℕ) (p : Canvas V α) :
    (matching P).Holds n p ↔ (view p).Matches P := by
  rw [matching,Recipe.holds_single,overlap_zero_iff]
  simp only [mem_filter,mem_univ,true_and]
  rfl

theorem quota_poly (hm : ComputableInPolyTime m encUnary encUnary) (c : Bool) :
    ComputableInPolyTime (fun n => quota (m n) c) encUnary encUnary := by
  cases c
  · exact unary_add' (unary_div' hm (const 2)) (const 1)
  · exact unary_div' hm (const 2)

theorem choose_two_poly (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun n => (g n).choose 2) encUnary encUnary := by
  simp only [Nat.choose_two_right]
  exact unary_div' (unary_mul' hg (unary_sub' hg (const 1))) (const 2)

def setup (hm : ComputableInPolyTime m encUnary encUnary) : Plan α :=
  .and (.all fun c : Tag => tally 1 (by decide) (· = c) (quota_poly hm c.2)) <|
  .and (.all fun c : Tag => tally 2 (by decide) (· = Edge.filler c)
    (choose_two_poly (quota_poly hm c.2))) <|
  .and (.allow 1 2 (by decide) (by decide) permits) <|
  .and (.all fun c : Tag => tally 2 (by decide) (· = Edge.arrow c) (unary_div' hm (const 2))) <|
  .and (.all fun c : Tag => matching (· = Edge.arrow c)) <|
  .and (tally 2 (by decide) zero hm) (matching zero)

omit [DecidableEq V] [Fintype α] in
private theorem points (p : Canvas V α) (P : Tag → Prop) :
    num (p 1) P = num (view p).color P := by
  symm
  apply card_bij (fun v _ => pt v)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ eq => pt.injective eq
  · intro s hs
    obtain ⟨v,rfl⟩ := pt.surjective s
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩,rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype α] in
private theorem point_rules (p : Canvas V α) :
    (∀ (s : Cell V 1) (t : Cell V 2), s.val ⊆ t.val → permits (p 1 s) (p 2 t)) ↔
    ∀ v t, v ∈ t.val → permits ((view p).color v) ((view p).label t) := by
  constructor
  · exact fun h v t hv => h (pt v) t (singleton_subset_iff.mpr hv)
  · intro h s t sub
    obtain ⟨v,rfl⟩ := pt.surjective s
    exact h v t (singleton_subset_iff.mp sub)

theorem setup_iff (hm : ComputableInPolyTime m encUnary encUnary) (n : ℕ) (p : Canvas V α) :
    (setup hm).Holds n p ↔ (view p).Tests (m n) := by
  simp only [setup,Recipe.holds_and,Recipe.holds_all,Recipe.holds_allow,tally_iff,
    matching_iff,point_rules]
  exact ⟨fun h => ⟨⟨fun c => (points p (· = c)).symm.trans (h.1 c),h.2.1,h.2.2.1⟩,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩,
    fun h => ⟨fun c => (points p (· = c)).trans (h.points c),h.fillers,h.ends,h.count,h.matching,h.zeros,h.disjoint⟩⟩

def rules (hm : ComputableInPolyTime m encUnary encUnary)
    (hl : ComputableInPolyTime ℓ encUnary encUnary) (hb : ComputableInPolyTime b encUnary encUnary)
    (R : Rules α) (L W : Test α) : Plan α :=
  .and (setup hm) <|
  .and (tally 3 (by decide) (· ≠ none) (unary_mul' (unary_mul' (const 2) hm)
      (unary_sub' hm (const 1)))) <|
  .and (.allow 2 3 (by decide) (by decide) (accepts R)) <|
  .and (tally 2 (by decide) (carrying fun t => ¬site R t) (const 0)) <|
  .and (tally 2 (by decide) (carrying fun t => inspect L t = true) hl)
    (tally 2 (by decide) (carrying fun t => inspect W t = true) hb)

def exterior (α : Type) [Fintype α] (s : Fin 4) : PrimeSearch.Statistic (tier (alphabet α)) :=
  population (A := alphabet α) 2 (by decide)
    (univ.filter (show alphabet α 2 → Prop from carrying fun t => t.sides s = true))

private theorem extent (p : Canvas V α) (s : Fin 4) :
    quantity p (exterior α s) =
    num (view p).label (carrying fun t => t.sides s = true) := by
  rw [exterior,quantity_population,num]
  apply congrArg Finset.card
  ext
  rw [mem_cells,mem_filter,mem_filter,and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
  rfl

variable [Nonempty α]

theorem rules_iff (hm : ComputableInPolyTime m encUnary encUnary)
    (hl : ComputableInPolyTime ℓ encUnary encUnary) (hb : ComputableInPolyTime b encUnary encUnary)
    (R : Rules α) (L W : Test α) (n : ℕ) (odd : m n = 2*(m n/2)+1) (p : Canvas V α) :
    (rules hm hl hb R L W).Holds n p ∧ (∑ s, quantity p (exterior α s)) = 4*m n ↔
    Valid (m n) R L W (ℓ n) (b n) (view p) ∧ triples p = (view p).faces := by
  simp only [rules,Recipe.holds_and,setup_iff,tally_iff,Recipe.holds_allow,extent]
  constructor
  · rintro ⟨⟨h,count,test,site,tallies⟩,sides⟩
    have chk : (view p).checks (m n) R (triples p) :=
      ⟨count, fun t s sub => test s t sub⟩
    obtain ⟨all,eq⟩ := (h.canonical odd _).mp chk
    exact ⟨⟨h,all,site,sides,tallies⟩,eq⟩
  · rintro ⟨⟨h,all,site,sides,tallies⟩,eq⟩
    obtain ⟨count,test⟩ := (h.canonical odd _).mpr ⟨all,eq⟩
    exact ⟨⟨h,count,fun s t sub => test t s sub,site,tallies⟩,sides⟩

end GraphCounting.Wilf.Diagonal
