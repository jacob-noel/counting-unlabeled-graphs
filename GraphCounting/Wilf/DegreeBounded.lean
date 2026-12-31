module

public import GraphCounting.Wilf.DegreeNormalize

/-! # The bounded-degree transformation in §11.1

On mixed pairs use the mark of the endpoint in the smaller color class.
The complement mask can be recomputed from the colors alone.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Bounded

open Insertion.Cost Finset
open scoped Classical

variable {n k : ℕ} {G H : SimpleGraph (Fin n)}

def paint (G : SimpleGraph (Fin n)) (i : Fin n) := high n (G.degree i)

def part (c : Fin n → Bool) (b : Bool) := univ.filter fun i => c i = b

theorem opposite (c : Fin n → Bool) (b : Bool) :
    part c (!b) = univ.filter fun i => ¬ c i = b := by
  ext i
  cases h : c i <;> cases b <;> simp [part,h]

theorem parts (c : Fin n → Bool) (b : Bool) :
    (part c b).card + (part c (!b)).card = n := by
  rw [opposite,part,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem mixed (c : Fin n → Bool) (b : Bool) :
    (part c b).card * (part c (!b)).card ≤ total G c := by
  have h (v) (hv : v ∈ part c b) (w) (hw : w ∈ part c (!b)) :
      mark G c v w + mark G c w v = 1 := by
    have diff : c v ≠ c w := by
      rw [(mem_filter.mp hv).2,(mem_filter.mp hw).2]
      cases b <;> decide
    rw [pair_cost c (fun e => diff (congrArg c e)),ite_eq_right diff]
  let row (i) := ∑ j, mark G c i j
  have sub (i) (t : Finset (Fin n)) : ∑ j ∈ t, mark G c i j ≤ row i :=
    sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  calc
    _ = ∑ v ∈ part c b, ∑ w ∈ part c (!b), (mark G c v w + mark G c w v) := by
      symm
      refine Eq.trans (sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i hi j hj) ?_
      simp
    _ ≤ ∑ v ∈ part c b, row v + ∑ w ∈ part c (!b), row w := by
      simp only [sum_add_distrib]
      rw [sum_comm (s := part c b) (t := part c (!b)) (f := fun i j => mark G c j i)]
      exact Nat.add_le_add (sum_le_sum fun i _ => sub i _) (sum_le_sum fun i _ => sub i _)
    _ = total G c := by
      rw [opposite,part,sum_filter_add_sum_filter_not]
      rfl

def smaller (c : Fin n → Bool) := decide ((part c true).card ≤ (part c false).card)

theorem small (c : Fin n → Bool) (hc : total G c ≤ n*k) :
    (part c (smaller c)).card ≤ 2*k := by
  let b := smaller c
  have le : (part c b).card ≤ (part c (!b)).card := by
    unfold b smaller
    by_cases e : (part c true).card ≤ (part c false).card
    · simp [e]
    · simp [e,le_of_not_ge e]
  have prod := (mixed c b).trans hc
  have size := parts c b
  change (part c b).card ≤ 2*k
  by_cases pos : 0 < (part c (!b)).card
  · apply le_of_mul_le_mul_right _ pos
    nlinarith [Nat.mul_le_mul_right k le]
  · omega

def flipPair (c : Fin n → Bool) (i j : Fin n) :=
  if c i = c j then c i else smaller c

def transform (c : Fin n → Bool) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj i j := (if flipPair c i j then Gᶜ else G).Adj i j
  symm := by
    constructor
    intro i j h
    have e : flipPair c j i = flipPair c i j := by
      unfold flipPair
      by_cases eq : c i = c j <;> simp [eq,Ne.symm]
    rw [e]
    exact h.symm
  loopless := ⟨fun _ h => h.ne rfl⟩

theorem recover (c : Fin n → Bool) (G : SimpleGraph (Fin n)) :
    transform c (transform c G) = G := by
  ext i j
  by_cases eq : i = j
  · subst j; simp
  · cases e : flipPair c i j <;> simp [transform, e, SimpleGraph.compl_adj,eq]

theorem marked (c : Fin n → Bool) (i j : Fin n) :
    mark (transform c G) (fun _ => false) i j ≤ mark G c i j +
      if c j = smaller c then 1 else 0 := by
  by_cases e : c j = smaller c
  · rw [ite_eq_left e]
    exact (show mark (transform c G) (fun _ => false) i j ≤ 1 by
      unfold mark; split_ifs <;> omega).trans (Nat.le_add_left _ _)
  have sel : flipPair c i j = c i := by
    unfold flipPair
    cases h : c i <;> cases g : c j <;> cases f : smaller c <;> simp_all
  simp [mark,transform,sel]

theorem degree_bound (h : ∀ d, min (G.degree d) (n-1-G.degree d) ≤ k) (i : Fin n) :
    (transform (paint G) G).degree i ≤ 3*k := by
  have lim (v : Fin n) : ∑ w, mark G (paint G) v w ≤ k := by
    rw [at_vertex,paint,charge_high]
    exact h v
  have le : total G (paint G) ≤ n*k := by
    simpa [total] using sum_le_sum (s := univ) (fun v _ => lim v)
  have cap := small _ le
  have eq := sum_le_sum (s := univ) (fun j _ => marked (G := G) (paint G) i j)
  rw [at_vertex, sum_add_distrib, sum_boole] at eq
  change (transform (paint G) G).degree i ≤
    (∑ j, mark G (paint G) i j) + (part (paint G) (smaller (paint G))).card at eq
  exact eq.trans ((Nat.add_le_add (lim i) cap).trans (by omega))

theorem paint_map (e : G ≃g H) (i : Fin n) : paint H (e i) = paint G i := by
  rw [paint,paint,e.degree_eq]

theorem smaller_map {c c' : Fin n → Bool} (e : Fin n ≃ Fin n)
    (same : ∀ i, c' (e i) = c i) : smaller c' = smaller c := by
  have eq (b : Bool) : (part c b).card = (part c' b).card := by
    refine card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro i hi; simpa [part,same] using hi
    · intro j hj
      exact ⟨e.symm j,by simpa [part,← same] using hj,e.apply_symm_apply _⟩
  rw [smaller,smaller,eq,eq]

def relabel {c c' : Fin n → Bool} (e : G ≃g H) (same : ∀ i, c' (e i) = c i) :
    transform c G ≃g transform c' H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro i j
    have sel : flipPair c' (e i) (e j) = flipPair c i j := by
      rw [flipPair,flipPair,same,same,smaller_map e.toEquiv same]
    change (transform c' H).Adj (e i) (e j) ↔ (transform c G).Adj i j
    cases h : flipPair c i j <;> simp [transform,sel,h,SimpleGraph.compl_adj,e.map_adj_iff]

theorem colored_iff :
    Nonempty (G ≃g H) ↔
      ∃ e : transform (paint G) G ≃g transform (paint H) H, ∀ i, paint H (e i) = paint G i := by
  constructor
  · rintro ⟨e⟩
    exact ⟨relabel e (paint_map e),paint_map e⟩
  · rintro ⟨e,same⟩
    have iso := relabel e same
    rw [recover,recover] at iso
    exact ⟨iso⟩

end GraphCounting.Wilf.Degrees.Bounded
