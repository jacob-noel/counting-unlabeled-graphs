module

public import GraphCounting.Wilf.DiagonalPairs

/-! # Translating the five intersection tests to ordered pairs -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal.Drawing

open Finset
open scoped Classical

variable {V α : Type} [Fintype V] [DecidableEq V] {d : Drawing V α} {m : ℕ}

def chosen (d : Drawing V α) (c : Tag) :=
  univ.filter fun u : V × V => d.color u.1 = c ∧ d.Arrow u.1 u.2

def zeroes [Nonempty α] (d : Drawing V α) (a : Bool) :=
  univ.filter fun u : V × V =>
    d.axis u.1 = a ∧ d.axis u.2 = !a ∧ (d.get u.1 u.2).1 = 1

def Separate (E : Finset (V × V)) : Prop :=
  Set.InjOn Prod.fst (E : Set (V × V)) ∧ Set.InjOn Prod.snd (E : Set (V × V))

private theorem oriented {P : Edge α → Prop} {E : Finset (V × V)}
    (orient : ∀ x y, P (d.edge x y) ↔ (x,y) ∈ E ∨ (y,x) ∈ E)
    (tags : ∀ x ∈ E, ∀ y ∈ E, x.1 ≠ y.2) :
    num d.label P = E.card ∧ (d.Matches P ↔ Separate E) := by
  let toPair (x : V × V) (h : x ∈ E) := pair x.1 x.2 (tags x h x h)
  have good (x : V × V) (h : x ∈ E) : P (d.label (toPair x h)) := by
    dsimp [toPair]
    rw [edge_pair]
    exact (orient _ _).mpr (.inl h)
  have cover (s : Pairs V) (hs : P (d.label s)) : ∃ x, ∃ hx : x ∈ E, toPair x hx = s := by
    obtain ⟨x,y,h,rfl⟩ := pair_cases s
    rw [edge_pair] at hs
    rcases (orient _ _).mp hs with hit | hit
    · exact ⟨(x,y), hit, rfl⟩
    · exact ⟨(y,x), hit, pair_symm _ _ h.symm⟩
  have inj (x : V × V) (hx : x ∈ E) (y : V × V) (hy : y ∈ E)
      (eq : toPair x hx = toPair y hy) : x = y := by
    rcases pair_eq.mp eq with ⟨a,b⟩|⟨bad,_⟩
    · exact Prod.ext a b
    · exact (tags x hx y hy bad).elim
  have meet (x : V × V) (hx : x ∈ E) (y : V × V) (hy : y ∈ E) :
      ((toPair x hx).val ∩ (toPair y hy).val).Nonempty ↔ x.1 = y.1 ∨ x.2 = y.2 := by
    unfold Finset.Nonempty
    simp only [ mem_inter, toPair, pair, mem_insert, mem_singleton]
    have := tags x hx y hy
    have := tags y hy x hx
    constructor
    · rintro ⟨a,ha,hb⟩
      grind
    · rintro (e|e)
      · exact ⟨x.1,.inl rfl,.inl e⟩
      · exact ⟨x.2,.inr rfl,.inr e⟩
  constructor
  · symm
    apply card_bij toPair
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _, good x hx⟩
    · exact inj
    · exact fun s hs => cover s (mem_filter.mp hs).2
  · constructor
    · intro h
      have eq (x : V × V) (hx : x ∈ E) (y : V × V) (hy : y ∈ E)
          (share : x.1 = y.1 ∨ x.2 = y.2) :=
        inj x hx y hy (h _ _ (good x hx) (good y hy) ((meet x hx y hy).mpr share))
      exact ⟨fun _ hx _ hy same => eq _ hx _ hy (.inl same),
        fun _ hx _ hy same => eq _ hx _ hy (.inr same)⟩
    · intro h s t hs ht shared
      obtain ⟨x,hx,rfl⟩ := cover s hs
      obtain ⟨y,hy,rfl⟩ := cover t ht
      have eq : x = y := ((meet x hx y hy).mp shared).elim
        (h.1 hx hy) (h.2 hx hy)
      subst y
      rfl

theorem Base.oriented_arrows (h : d.Base m) (c : Tag) :
    num d.label (· = .arrow c) = (d.chosen c).card ∧
      (d.Matches (· = .arrow c) ↔ Separate (d.chosen c)) := by
  apply oriented
  · intro x y
    simp only [chosen,mem_filter,mem_univ,true_and]
    refine ⟨h.orient, ?_⟩
    rintro (⟨rfl,e⟩|⟨rfl,e⟩)
    · exact e
    · exact (d.symm x y).trans e
  · intro x hx y hy eq
    obtain ⟨xv,_⟩ := (mem_filter.mp hx).2
    obtain ⟨yv,ar⟩ := (mem_filter.mp hy).2
    have b := (h.arrow ar).2.1
    have eq' : d.bit y.2 = d.bit y.1 := congrArg Prod.snd (by rw [← eq,xv,yv])
    rw [eq'] at b
    simp at b

theorem Base.oriented_zero [Nonempty α] (h : d.Base m) (a : Bool) :
    num d.label zero = (d.zeroes a).card ∧
      (d.Matches zero ↔ Separate (d.zeroes a)) := by
  apply oriented
  · intro x y
    simp only [zeroes,mem_filter,mem_univ,true_and,d.get_symm y x]
    by_cases ne : d.axis x = d.axis y
    · rcases h.same ne with ⟨_,e⟩|⟨_,e|e|e⟩
      · simp [e,zero,ne]; grind
      · simp [e,zero,ne]; grind
      · unfold Arrow at e; simp [e,zero,ne]; grind
      · unfold Arrow at e; rw [d.symm y x] at e; simp [e,zero,ne]; grind
    rw [h.mixed ne]
    cases hx : d.axis x <;> cases hy : d.axis y <;> cases a <;>
      simp_all [zero,cross]
  · intro x hx y hy eq
    have xh := (mem_filter.mp hx).2.1
    have yh := (mem_filter.mp hy).2.2.1
    rw [eq,yh] at xh
    simp at xh

omit [DecidableEq V] in
theorem Base.size (h : d.Base m) (odd : m = 2*(m/2)+1) (a : Bool) :
    (d.group a).card = m := by
  have part := card_filter_add_card_filter_not (s := d.group a) (p := fun v => d.bit v = false)
  have n (b : Bool) : ((d.group a).filter fun v => d.bit v = b).card = quota m b := by
    apply Eq.trans _ (h.points (a,b))
    apply congrArg Finset.card
    ext x
    rw [mem_filter,group,mem_filter]; simp [axis,bit,Prod.ext_iff]
  rw [n, show ((d.group a).filter fun v => ¬d.bit v = false) =
    ((d.group a).filter fun v => d.bit v = true) by simp, n] at part
  simp only [quota,Bool.false_eq_true,ite_false,ite_true] at part
  omega

theorem Tests.chain (h : d.Tests m) (odd : m = 2*(m/2)+1) (a : Bool) :
    Chain (d.group a) (d.arrows a) Prod.fst Prod.snd := by
  have cnt (b : Bool) : (d.chosen (a,b)).card = m/2 :=
    (h.oriented_arrows (a,b)).1.symm.trans (h.count _)
  have sep (b : Bool) := (h.oriented_arrows (a,b)).2.mp (h.matching _)
  have pick (e : V × V) (he : e ∈ d.arrows a) : e ∈ d.chosen (a,d.bit e.1) :=
    mem_filter.mpr ⟨mem_univ _, Prod.ext (mem_filter.mp he).2.1 rfl,(mem_filter.mp he).2.2⟩
  constructor
  · exact fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
  · intro e he
    obtain ⟨ax,ar⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, (h.arrow ar).1.trans ax⟩
  · intro e he f hf eq
    apply (sep (d.bit e.1)).1 (pick e he) _ eq
    rw [eq]
    exact pick f hf
  · intro e he f hf eq
    have same : d.bit e.1 = d.bit f.1 := by
      have k := (h.arrow (mem_filter.mp he).2.2).2.1
      rw [eq,(h.arrow (mem_filter.mp hf).2.2).2.1] at k
      simpa using k.symm
    apply (sep (d.bit e.1)).2 (pick e he) _ eq
    rw [same]
    exact pick f hf
  · have filter (b : Bool) : ((d.arrows a).filter fun e => d.bit e.1 = b) =
        d.chosen (a,b) := by
      ext e
      simp [arrows,chosen,axis,bit,Prod.ext_iff,and_assoc,and_comm]
    have part := card_filter_add_card_filter_not (s := d.arrows a) (p := fun e => d.bit e.1 = false)
    simp only [Bool.not_eq_false,filter,cnt] at part
    rw [h.size odd]
    omega

end GraphCounting.Wilf.Diagonal.Drawing
