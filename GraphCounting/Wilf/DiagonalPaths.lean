module

public import GraphCounting.Wilf.DiagonalTriples

/-! # From the five matching tests to the unique grid order -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Diagonal

open Finset Tiles
open scoped Classical

abbrev Listing (V : Type) (m : ℕ) := (Bool × Fin m) ≃ V

def parity {m : ℕ} (i : Fin m) : Bool := decide (i.val % 2 = 1)

theorem parity_step {m : ℕ} {i j : Fin m} (eq : i.val + 1 = j.val) :
    parity j = !parity i := by
  rw [Bool.eq_iff_iff]; simp [parity]
  omega

namespace Drawing

variable {V α : Type} [DecidableEq V] [Fintype V] [Nonempty α]
  {d : Drawing V α} {m : ℕ} {R : Rules α}

theorem Tests.partner (h : d.Tests m) (odd : m = 2*(m/2)+1) (x : V) :
    ∃ z, d.axis z ≠ d.axis x ∧ (d.get x z).1 = 1 := by
  let a := d.axis x
  have sep := (h.oriented_zero a).2.mp h.disjoint
  have eq : (d.zeroes a).image Prod.fst = d.group a := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun _ he => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    · rw [card_image_of_injOn sep.1, h.size odd, ← (h.oriented_zero a).1, h.zeros]
  have mem : x ∈ (d.zeroes a).image Prod.fst := by rw [eq]; simp [group,a]
  obtain ⟨⟨y,z⟩,he,rfl⟩ := mem_image.mp mem
  obtain ⟨ax,az,g⟩ := (mem_filter.mp he).2
  exact ⟨z,by rw [az,ax]; simp,g⟩

theorem Tests.partner_unique (h : d.Tests m) {x y z : V}
    (ne : d.axis y = d.axis x) (other : d.axis z ≠ d.axis x)
    (g : (d.get x z).1 = 1) (g' : (d.get y z).1 = 1) : x = y := by
  have opp : d.axis z = !(d.axis x) := by grind
  have sep := (h.oriented_zero (d.axis x)).2.mp h.disjoint
  have hx : (x,z) ∈ d.zeroes (d.axis x) := mem_filter.mpr ⟨mem_univ _,rfl,opp,g⟩
  have hy : (y,z) ∈ d.zeroes (d.axis x) := mem_filter.mpr ⟨mem_univ _,ne,opp,g'⟩
  exact congrArg Prod.fst (sep.2 hx hy rfl)

/-- Along any path the signs are monotone in the direction of its axis. -/
theorem Tests.mono (h : d.Tests m) (all : d.complete R) {x y : V}
    (path : Relation.ReflTransGen d.Arrow x y) :
    d.axis y = d.axis x ∧ ∀ z, d.axis z ≠ d.axis x →
      (if d.axis x then (d.get y z).1 ≤ (d.get x z).1 else
        (d.get x z).1 ≤ (d.get y z).1) := by
  induction path with
  | refl => simp
  | @tail y k _ ar ih =>
    refine ⟨(h.arrow ar).1.trans ih.1,fun z hz => ?_⟩
    have prev := ih.2 z hz
    have step := all ((y,k),z) ⟨ar,by change d.axis z ≠ d.axis y; rwa [ih.1]⟩
    cases a : d.axis x <;>
      simp [pass,compareData,ih.1,a] at prev step ⊢ <;> omega

/-- A cycle would have a constant sign at every point of the other axis.
Following the zero of its first vertex violates the zero matching. -/
theorem Tests.no_cycle (h : d.Tests m) (odd : m = 2*(m/2)+1) (all : d.complete R)
    (x : V) : ¬ Relation.TransGen d.Arrow x x := by
  intro cycle
  obtain ⟨y,xy,yx⟩ := Relation.TransGen.head'_iff.mp cycle
  obtain ⟨ax,_,ne⟩ := h.arrow xy
  obtain ⟨z,hz,g⟩ := h.partner odd x
  have forth := (h.mono all (.single xy)).2 z hz
  have back := (h.mono all yx).2 z (by rwa [ax])
  apply ne
  apply h.partner_unique ax hz g
  cases a : d.axis x <;> simp [ax,a] at forth back <;> omega

/-- The acyclic paths are ranked by predecessor count. The edge count
then forces a single path by the endpoint calculation in Chain.ranks. -/
theorem Tests.ranks (h : d.Tests m) (odd : m = 2*(m/2)+1) (all : d.complete R)
    (a : Bool) :
    ∃ r : V → ℕ, (∀ v ∈ d.group a, r v < m) ∧
      ∀ e ∈ d.arrows a, r e.1 < r e.2 := by
  let pred (x : V) := (d.group a).filter fun v => Relation.TransGen d.Arrow v x
  have miss (x : V) : x ∉ pred x := by simp [pred,h.no_cycle odd all]
  refine ⟨fun x => (pred x).card, ?_, ?_⟩
  · intro x hx
    rw [← h.size odd a]
    exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x,hx,miss x⟩)
  · intro e he
    obtain ⟨ax,ar⟩ := (mem_filter.mp he).2
    have step : Relation.TransGen d.Arrow e.1 e.2 := .single ar
    have sub : pred e.1 ⊆ pred e.2 := by
      intro x hx
      obtain ⟨hm,p⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm,p.trans step⟩
    exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨e.1,
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ax⟩,step⟩,miss _⟩)

structure Ordered (d : Drawing V α) (e : Listing V m) : Prop where
  axis : ∀ a i, d.axis (e (a,i)) = a
  arrow : ∀ a i j, d.Arrow (e (a,i)) (e (a,j)) ↔ i.val+1 = j.val

theorem Tests.order (h : d.Tests m) (odd : m = 2*(m/2)+1) (all : d.complete R) :
    ∃ e : Listing V m, d.Ordered e := by
  choose r bound inc using h.ranks odd all
  have grow (a : Bool) := (h.chain odd a).ranks (h.size odd a) (r a) (bound a) (inc a)
  choose p inj mem rank cover step using fun a => (grow a).2
  have color (a i) : d.axis (p a i) = a := (mem_filter.mp (mem a i)).2
  have bij : Function.Bijective (fun x : Bool × Fin m => p x.1 x.2) := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ (eq : p a i = p b j)
      have same := (color a i).symm.trans ((congrArg d.axis eq).trans (color b j))
      subst b
      rw [inj a eq]
    · intro v
      obtain ⟨i,eq⟩ := cover (d.axis v) v (by simp [group])
      exact ⟨(d.axis v,i),eq⟩
  let e := Equiv.ofBijective _ bij
  refine ⟨e,color,?_⟩
  intro a i j
  change d.Arrow (p a i) (p a j) ↔ _
  constructor
  · intro ar
    have hit : (p a i,p a j) ∈ d.arrows a := mem_filter.mpr ⟨mem_univ _,color a i,ar⟩
    simpa only [rank] using (grow a).1 _ hit
  · intro next
    obtain ⟨⟨x,y⟩,he,hx,hy⟩ := step a i j next
    change x = p a i at hx
    change y = p a j at hy
    rw [← hx,← hy]
    exact (mem_filter.mp he).2.2

variable {e : Listing V m}

omit [Fintype V] [Nonempty α] in
theorem Ordered.locate (o : d.Ordered e) {v : V} {a : Bool} (ax : d.axis v = a) :
    ∃ i, e (a,i) = v := by
  obtain ⟨⟨b,i⟩,rfl⟩ := e.surjective v
  rw [o.axis] at ax
  exact ⟨i,by rw [ax]⟩

omit [Fintype V] [Nonempty α] in
theorem Ordered.unique (o : d.Ordered e) {f : Listing V m} (p : d.Ordered f) : e = f := by
  apply Equiv.ext
  rintro ⟨a,i⟩
  choose k eq using fun j => p.locate (o.axis a j)
  have seq (j l : Fin m) (h : j.val+1 = l.val) : (k j).val+1 = (k l).val := by
    rw [← p.arrow,eq,eq]
    exact (o.arrow _ _ _).mpr h
  have mono : StrictMono k := by
    intro j l lt
    induction n : l.val-j.val generalizing j with
    | zero => omega
    | succ t ih =>
      let j' : Fin m := ⟨j.val+1, by omega⟩
      have strict : k j < k j' := (seq j j' rfl).le
      by_cases h : j' = l
      · rwa [h] at strict
      · exact strict.trans (@ih j' (lt_of_le_of_ne (show j.val+1 ≤ l.val from lt) h)
          (by dsimp [j']; omega))
  simpa [mono.eq_id] using (eq i).symm

omit [Nonempty α] in
theorem Tests.colors (h : d.Tests m) (odd : m = 2*(m/2)+1) (o : d.Ordered e)
    (a : Bool) (i : Fin m) : d.color (e (a,i)) = (a,parity i) := by
  refine Prod.ext (o.axis a i) ?_
  change d.bit (e (a,i)) = parity i
  induction n : i.val generalizing i with
  | zero =>
    have sat : (d.chosen (a,false)).image Prod.snd =
        univ.filter (fun x => d.color x = (a,true)) := by
      apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp hv
        obtain ⟨col,ar⟩ := (mem_filter.mp he).2
        obtain ⟨ax,bt,_⟩ := h.arrow ar
        exact mem_filter.mpr ⟨mem_univ _, Prod.ext (ax.trans (show d.axis u = a from congrArg Prod.fst col))
          (bt.trans (by change (!d.bit u) = true; simp [bit, show d.color u = _ from col]))⟩
      · rw [card_image_of_injOn ((h.oriented_arrows _).2.mp (h.matching _)).2,
          ← (h.oriented_arrows _).1,h.count]
        simpa [num,quota] using (h.points (a,true)).le
    have zero : parity i = false := by simp [parity,n]
    rw [zero]
    by_contra bad
    have c : d.color (e (a,i)) = (a,true) := Prod.ext (o.axis a i)
      (show d.bit (e (a,i)) = true from by simpa using bad)
    obtain ⟨⟨x,y⟩,g,(eq : y = e (a,i))⟩ := mem_image.mp
      (show e (a,i) ∈ (d.chosen (a,false)).image Prod.snd by rw [sat]; simp [c])
    obtain ⟨l,ar⟩ := (mem_filter.mp g).2
    obtain ⟨j,hj⟩ := o.locate (v := x) (a := a) (congrArg Prod.fst l)
    change d.Arrow x y at ar
    rw [eq,← hj, o.arrow] at ar
    omega
  | succ t ih =>
    let j : Fin m := ⟨t,by omega⟩
    have step : j.val + 1 = i.val := n.symm
    rw [(h.arrow ((o.arrow a j i).mpr step)).2.1, ih j rfl,parity_step step]

theorem Tests.signs (h : d.Tests m) (odd : m = 2*(m/2)+1) (all : d.complete R)
    (o : d.Ordered e) : (fun i j => (d.get (e (false,i)) (e (true,j))).1) = sign := by
  let g := fun i j => (d.get (e (false,i)) (e (true,j))).1
  have zeros (i : Fin m) : ∃ j, g i j = 1 := by
    obtain ⟨z,ne,eq⟩ := h.partner odd (e (false,i))
    rw [o.axis] at ne
    obtain ⟨j,rfl⟩ := o.locate (a := true) (by simpa using ne : d.axis z = true)
    exact ⟨j,eq⟩
  choose p good using zeros
  have inj : Function.Injective p := by
    intro i j eq
    have iz := good i
    rw [eq] at iz
    have same := h.partner_unique (x := e (false,i)) (y := e (false,j))
      (z := e (true,p j)) (by simp [o.axis]) (by simp [o.axis]) iz (good j)
    exact (Prod.mk.inj (e.injective same)).2
  apply unique_sign (Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩)
  · intro i j
    change g i j = 1 ↔ p i = j
    constructor
    · intro z
      have same := h.partner_unique (x := e (true,p i)) (y := e (true,j))
        (z := e (false,i)) (by simp [o.axis]) (by simp [o.axis])
        (by rw [get_symm]; exact good i) (by rw [get_symm]; exact z)
      exact (Prod.mk.inj (e.injective same)).2
    · rintro rfl; exact good i
  · intro i k j adj
    have := all ((e (false,i),e (false,k)),e (true,j))
      ⟨(o.arrow _ _ _).mpr adj,by simp [o.axis]⟩
    simp [pass,compareData,o.axis] at this
    exact this.1
  · intro i k j adj
    have test := all ((e (true,k),e (true,j)),e (false,i))
      ⟨(o.arrow _ _ _).mpr adj,by simp [o.axis]⟩
    simp [pass,compareData,o.axis] at test
    rw [get_symm d (e (false,i)),get_symm d (e (false,i))]
    exact test.1

end Drawing

end GraphCounting.Wilf.Diagonal
