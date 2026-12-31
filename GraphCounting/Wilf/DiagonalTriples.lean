module

public import GraphCounting.Wilf.DiagonalTests

/-! # Active triples are exactly the comparisons, §6.3 -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal.Drawing

open Finset Tiles
open scoped Classical

abbrev Step (V : Type) := (V × V) × V

variable {V α : Type} [DecidableEq V] [Fintype V] {d : Drawing V α} {m : ℕ}

def eligible (d : Drawing V α) (u : Step V) : Prop :=
  d.Arrow u.1.1 u.1.2 ∧ d.axis u.2 ≠ d.axis u.1.1

def support (u : Step V) : Finset V := {u.1.1,u.1.2,u.2}

theorem eligible.size (h : d.Base m) {u : Step V} (s : d.eligible u) : (support u).card = 3 := by
  obtain ⟨ax,_,ne⟩ := h.arrow s.1
  have := s.2
  exact card_eq_three.mpr ⟨_,_,_,ne,by grind,by grind,rfl⟩

theorem eligible.unique (h : d.Base m) {u v : Step V} (s : d.eligible u) (t : d.eligible v)
    (eq : support u = support v) : u = v := by
  obtain ⟨⟨x,y⟩,z⟩ := u
  obtain ⟨⟨a,b⟩,c⟩ := v
  change d.Arrow x y ∧ d.axis z ≠ d.axis x at s
  change d.Arrow a b ∧ d.axis c ≠ d.axis a at t
  obtain ⟨ax,_,ne⟩ := h.arrow s.1
  obtain ⟨ab,_,na⟩ := h.arrow t.1
  have all (w : V) : w = x ∨ w = y ∨ w = z ↔ w = a ∨ w = b ∨ w = c := by
    simpa only [support,mem_insert,mem_singleton] using
      show w ∈ support ((x,y),z) ↔ w ∈ support ((a,b),c) by rw [eq]
  have hx := (all x).mp (.inl rfl)
  have hy := (all y).mp (.inr (.inl rfl))
  have hz := (all z).mp (.inr (.inr rfl))
  have axis : d.axis x = d.axis a := by grind
  have same : z = c := by grind
  have eq' : x = a ∧ y = b ∨ x = b ∧ y = a := by grind
  rcases eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [same]
  · have e : d.color x = d.color y :=
      Edge.arrow.inj (s.1.symm.trans ((d.symm _ _).trans t.1))
    have bt := (h.arrow s.1).2.1
    simp [bit, e] at bt

def steps (d : Drawing V α) := univ.filter (eligible d)

theorem Tests.steps_card (h : d.Tests m) (odd : m = 2*(m/2)+1) :
    d.steps.card = 2*m*(m-1) := by
  have eq : d.steps = (d.arrows false ×ˢ d.group true) ∪ (d.arrows true ×ˢ d.group false) := by
    ext u
    simp only [steps,eligible,arrows,group,mem_union,mem_product,mem_filter,mem_univ,true_and]
    cases d.axis u.1.1 <;> cases d.axis u.2 <;> simp
  have dis : Disjoint (d.arrows false ×ˢ d.group true) (d.arrows true ×ˢ d.group false) := by
    rw [disjoint_left]
    simp [arrows]; grind
  have ar (a : Bool) : (d.arrows a).card = m-1 := by
    have := (h.chain odd a).size.trans (h.size odd a)
    omega
  rw [eq,card_union_of_disjoint dis,card_product,card_product,h.size odd,h.size odd,ar,ar]
  ring

variable [Nonempty α]

def pass (d : Drawing V α) (R : Rules α) (u : Step V) : Prop :=
  compareData R (d.axis u.1.1) (d.get u.1.1 u.2) (d.get u.1.2 u.2)

def record (d : Drawing V α) (u : Step V) : Tag × Data α :=
  (d.color u.1.1,d.get u.1.1 u.2)

def localRules (d : Drawing V α) (R : Rules α) (t : Finset V) (f : Face α) :=
  ∀ s : Pairs V, s.val ⊆ t → accepts R (d.label s) f

variable {R : Rules α}

theorem eligible.test (h : d.Base m) {u : Step V} (s : d.eligible u) (p : Tag × Data α) :
    d.localRules R (support u) (some p) ↔ p = d.record u ∧ d.pass R u := by
  obtain ⟨⟨x,y⟩,z⟩ := u
  obtain ⟨c,r⟩ := p
  change d.Arrow x y ∧ d.axis z ≠ d.axis x at s
  obtain ⟨ax,bt,ne⟩ := h.arrow s.1
  have xz : d.axis x ≠ d.axis z := Ne.symm s.2
  have yz : d.axis y ≠ d.axis z := ax ▸ xz
  have left : x ≠ z := fun e => xz (congrArg _ e)
  have right : y ≠ z := fun e => yz (congrArg _ e)
  have scope : d.localRules R (support ((x,y),z)) (some (c,r)) ↔
      accepts R (d.edge x y) (some (c,r)) ∧ accepts R (d.edge x z) (some (c,r)) ∧
      accepts R (d.edge y z) (some (c,r)) := by
    constructor
    · intro test
      rw [← edge_pair _ _ _ ne, ← edge_pair _ _ _ left, ← edge_pair _ _ _ right]
      exact ⟨test _ (by simp [pair,support]),test _ (by simp [pair,support]),
        test _ (by simp [pair,support])⟩
    · rintro ⟨a,b,c'⟩ l sub
      obtain ⟨v,w,neq,rfl⟩ := pair_cases l
      rw [edge_pair]
      simp [pair,support,insert_subset_iff] at sub
      have rev (i j : V) (h : accepts R (d.edge i j) (some (c,r))) :
          accepts R (d.edge j i) (some (c,r)) := by rwa [d.symm]
      have := rev _ _ a
      have := rev _ _ b
      have := rev _ _ c'
      have hv : v = x ∨ v = y ∨ v = z := sub.1
      have hw : w = x ∨ w = y ∨ w = z := sub.2
      rcases hv with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> first | assumption | contradiction
  rw [scope,s.1,h.mixed xz,h.mixed yz,ax]
  simp only [accepts,record,pass,Prod.mk.injEq,and_assoc]
  apply and_congr_right
  intro e
  subst c
  rw [bt]
  unfold cross bit axis
  cases (d.color x).1 <;> simp [eq_comm] <;> rintro rfl <;> rfl

omit [Nonempty α] in
theorem Base.active {t : Triples V} (h : d.Base m) {p : Tag × Data α}
    (test : d.localRules R t.val (some p)) : ∃ u, d.eligible u ∧ support u = t.val := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp t.property
  have pairTest (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (full : t.val = {a,b,c}) (same : d.axis a = d.axis b) :
      ∃ u, d.eligible u ∧ support u = t.val := by
    have ok (v w : V) (ne : v ≠ w) (sub : (pair v w ne).val ⊆ t.val) :
        accepts R (d.edge v w) (some p) := by
      rw [← d.edge_pair _ _ ne]
      exact test _ sub
    have arrow (v w : V) (e : d.axis v = d.axis w)
        (good : accepts R (d.edge v w) (some p)) : d.edge v w = .arrow p.1 := by
      rcases h.same e with ⟨_,bad⟩|⟨_,bad|bad|bad⟩
      · simp [bad,accepts] at good
      · simp [bad,accepts] at good
      · unfold Arrow at bad
        rw [bad] at good ⊢
        exact congrArg Edge.arrow (Eq.symm good)
      · unfold Arrow at bad
        rw [d.symm w v] at bad
        rw [bad] at good ⊢
        exact congrArg Edge.arrow (Eq.symm good)
    have ar := arrow _ _ same (ok a b ab (by simp [pair,full]))
    have other : d.axis c ≠ d.axis a := by
      intro ca
      have ad := arrow _ _ ca.symm (ok a c ac (by simp [pair,full]))
      have bd := arrow _ _ (same.symm.trans ca.symm) (ok b c bc (by simp [pair,full]))
      have diff {v w : V} (e : d.edge v w = .arrow p.1) : d.bit v ≠ d.bit w := by
        rcases h.orient e with ⟨_,e'⟩|⟨_,e'⟩ <;> have := (h.arrow e').2.1 <;> grind
      have := diff ar
      have := diff ad
      have := diff bd
      cases hv : d.bit a <;> cases hw : d.bit b <;> cases hu : d.bit c <;> grind
    rcases h.orient ar with ⟨_,e⟩|⟨_,e⟩
    · exact ⟨((a,b),c), ⟨e,other⟩, full.symm⟩
    · exact ⟨((b,a),c), ⟨e,by change d.axis c ≠ d.axis b; grind⟩,
        by simp [support,full,insert_comm]⟩
  by_cases a : d.axis x = d.axis y
  · exact pairTest x y z xy xz yz eq a
  by_cases b : d.axis x = d.axis z
  · exact pairTest x z y xz xy yz.symm (by rw [eq,pair_comm y z]) b
  exact pairTest y z x yz xy.symm xz.symm (by rw [eq,insert_comm x y,pair_comm x z])
    (by cases hx : d.axis x <;> cases hy : d.axis y <;> cases hz : d.axis z <;> grind)

def complete (d : Drawing V α) (R : Rules α) : Prop :=
  ∀ u, d.eligible u → d.pass R u

def checks (d : Drawing V α) (m : ℕ) (R : Rules α) (f : Triples V → Face α) :=
  num f (· ≠ none) = 2*m*(m-1) ∧ ∀ t, d.localRules R t.val (f t)

def activeFaces (f : Triples V → Face α) : Finset (Finset V) :=
  (univ.filter fun t => f t ≠ none).image Subtype.val

omit [Nonempty α] in
private theorem active_card (f : Triples V → Face α) :
    (activeFaces f).card = num f (· ≠ none) :=
  by
    rw [activeFaces,card_image_of_injective _ Subtype.val_injective,num]
    apply congrArg Finset.card
    ext t
    simp

omit [Nonempty α] in
private theorem active_iff (f : Triples V → Face α) (t : Triples V) :
    t.val ∈ activeFaces f ↔ f t ≠ none := by
  simp [activeFaces,show t.val.card = 3 from t.property]

omit [Nonempty α] in
private theorem support_card (h : d.Tests m) (odd : m = 2*(m/2)+1) :
    (d.steps.image support).card = 2*m*(m-1) := by
  rw [card_image_of_injOn, h.steps_card odd]
  exact fun _ hx _ hy => eligible.unique h.toBase (mem_filter.mp hx).2 (mem_filter.mp hy).2

/-- Equality of the two populations forces every comparison, including
the ones on the first and last rows. -/
theorem Tests.checks_iff (h : d.Tests m) (odd : m = 2*(m/2)+1)
    (f : Triples V → Face α) :
    d.checks m R f ↔ d.complete R ∧
      ∀ t p, f t = some p ↔ ∃ u, d.eligible u ∧ support u = t.val ∧ p = d.record u := by
  constructor
  · rintro ⟨count,localTest⟩
    have full : activeFaces f = d.steps.image support := by
      apply eq_of_subset_of_card_le
      · intro S hS
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hS
        obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp ht).2
        have test := localTest t
        rw [hp] at test
        obtain ⟨u,hu,eq⟩ := h.active test
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,eq⟩
      · rw [support_card h odd,active_card,count]
    have read (t : Triples V) (u : Step V) (hu : d.eligible u) (eq : support u = t.val) :
        f t = some (d.record u) ∧ d.pass R u := by
      have some : f t ≠ none := (active_iff _ _).mp (by
        rw [full]; exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,eq⟩)
      obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp some
      have test := localTest t
      rw [hp,← eq] at test
      obtain ⟨rfl,ok⟩ := hu.test h.toBase p |>.mp test
      exact ⟨hp,ok⟩
    refine ⟨fun u hu => (read ⟨_,hu.size h.toBase⟩ u hu rfl).2, fun t p => ⟨?_,?_⟩⟩
    · intro hp
      have test := localTest t
      rw [hp] at test
      obtain ⟨u,hu,eq⟩ := h.active test
      exact ⟨u,hu,eq,Option.some.inj (hp.symm.trans (read t u hu eq).1)⟩
    · rintro ⟨u,hu,eq,rfl⟩
      exact (read t u hu eq).1
  · rintro ⟨ok,read⟩
    constructor
    · rw [← active_card, ← support_card h odd]
      apply congrArg Finset.card
      ext S
      constructor
      · intro hS
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hS
        obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp ht).2
        obtain ⟨u,hu,eq,_⟩ := (read t p).mp hp
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,eq⟩
      · intro hS
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hS
        have elig : d.eligible u := (mem_filter.mp hu).2
        let t : Triples V := ⟨_,elig.size h.toBase⟩
        exact (active_iff f t).mpr (by rw [(read t _).mpr ⟨u,elig,rfl,rfl⟩]; simp)
    · intro t
      cases e : f t with
      | none => exact fun _ _ => trivial
      | some p =>
        obtain ⟨u,hu,eq,rfl⟩ := (read t p).mp e
        rw [← eq]
        exact (hu.test h.toBase _).mpr ⟨rfl,ok _ hu⟩

def faces (d : Drawing V α) (t : Triples V) : Face α :=
  if h : ∃ u, d.eligible u ∧ support u = t.val then some (d.record h.choose) else none

theorem Tests.canonical (h : d.Tests m) (odd : m = 2*(m/2)+1)
    (f : Triples V → Face α) : d.checks m R f ↔ d.complete R ∧ f = d.faces := by
  rw [h.checks_iff odd]
  have read (t : Triples V) (p : Tag × Data α) :
      d.faces t = some p ↔ ∃ u, d.eligible u ∧ support u = t.val ∧ p = d.record u := by
    unfold faces
    split
    next e =>
      obtain ⟨hu,eq⟩ := e.choose_spec
      constructor
      · intro he
        exact ⟨_,hu,eq,(Option.some.inj he).symm⟩
      · rintro ⟨v,hv,eq',rfl⟩
        rw [hu.unique h.toBase hv (eq.trans eq'.symm)]
    next e => exact ⟨by simp,fun ⟨u,hu,eq,_⟩ => (e ⟨u,hu,eq⟩).elim⟩
  apply and_congr_right
  intro _
  simp_rw [← read]
  exact ⟨fun eq => funext fun t => by
    specialize eq t
    cases e : f t <;> cases g : d.faces t <;> simp [e,g] at eq ⊢; grind,
    by rintro rfl; simp⟩

end GraphCounting.Wilf.Diagonal.Drawing
