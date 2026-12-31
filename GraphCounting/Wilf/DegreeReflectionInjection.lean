module

public import GraphCounting.Wilf.DegreeReflectionSchedule

/-! # Reversible transfer to prescribed middle degrees

The initial degrees alone reconstruct the schedule. Reading the schedule
backwards and reflecting at the first negative visits recovers the
labeled input graph. The forward test also excludes spurious decodings.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reflection

open scoped Classical

variable {n : ℕ} {b d : Profile n} {G : SimpleGraph (Fin n)}

def degrees (G : SimpleGraph (Fin n)) (i : Fin n) := G.degree i

def act (inverse : Bool) (m : Move) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  if h : m.1 < n ∧ m.2.1 < n then
    transfer G ⟨m.1,h.1⟩ ⟨m.2.1,h.2⟩ (if inverse then -(m.2.2 : ℤ) else m.2.2)
  else G

def advance (b : Profile n) (G : SimpleGraph (Fin n)) :=
  act false (move b (degrees G)) G

theorem advance_degrees (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i) :
    degrees (advance b G) = next b (degrees G) := by
  by_cases eq : degrees G = b
  · rw [advance, eq, next_idle, move_idle, act, dite_eq_right (by simp), eq]
  obtain ⟨u,v,c,step,h⟩ := move_exists mass eq
  have hit := (visit_spec h.distinct (Int.natCast_pos.mpr h.positive)
    (G := G) (h.gap balanced)).2.1
  rw [advance,next,step,act,dite_eq_left (And.intro u.isLt v.isLt)]
  change degrees (transfer G u v c) = _
  funext i
  by_cases hu : i = u
  · subst i
    simp only [update,ite_true,degrees,transfer]
    apply Int.ofNat_inj.mp
    erw [reflect_source, hit]
    have le : c ≤ G.degree u := h.amount.le.trans ((min_le_left _ _).trans (Nat.sub_le _ _))
    rw [Int.ofNat_sub le]
  by_cases hv : i = v
  · subst i
    simp only [update,Fin.val_inj,hu,ite_false,ite_true,degrees,transfer]
    apply Int.ofNat_inj.mp
    erw [reflect_target,hit,Int.natCast_add]
  simp only [update,Fin.val_inj,hu,hv,ite_false]
  exact reflect_away G u v ⟨hu,hv⟩ _

theorem advance_inverse (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i) :
    act true (move b (degrees G)) (advance b G) = G := by
  by_cases eq : degrees G = b
  · rw [advance,eq,move_idle]; simp [act]
  obtain ⟨u,v,c,step,h⟩ := move_exists mass eq
  rw [advance,step,act,act,dite_eq_left (And.intro u.isLt v.isLt),
    dite_eq_left (And.intro u.isLt v.isLt)]
  exact undo h.distinct (Int.natCast_pos.mpr h.positive) (h.gap balanced)

theorem stage_degrees (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i)
    (k : ℕ) : degrees ((advance b)^[k] G) = (next b)^[k] (degrees G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (next b),
      advance_degrees balanced (by rw [ih]; exact schedule_mass mass k), ih]

def retreat (b d : Profile n) (s : ℕ × SimpleGraph (Fin n)) :=
  let k := s.1-1
  (k,act true (move b ((next b)^[k] d)) s.2)

theorem retreat_advance (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i)
    (k : ℕ) :
    (retreat b (degrees G))^[k] (k,(advance b)^[k] G) = (0,G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,retreat,Function.iterate_succ_apply' (advance b)]
    simp only [Nat.add_sub_cancel]
    rw [← stage_degrees balanced mass k,advance_inverse balanced
      (by rw [stage_degrees balanced mass k]; exact schedule_mass mass k)]
    exact ih

def forward (b : Profile n) (G : SimpleGraph (Fin n)) := (advance b)^[n-1] G

def recover (b d : Profile n) (H : SimpleGraph (Fin n)) :=
  ((retreat b d)^[n-1] (n-1,H)).2

theorem degrees_forward (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i) :
    degrees (forward b G) = b :=
  (stage_degrees balanced mass (n-1)).trans (schedule_done mass)

theorem recover_forward (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i) :
    recover b (degrees G) (forward b G) = G :=
  congrArg Prod.snd (retreat_advance balanced mass (n-1))

/-- Labeled graphs with exactly the prescribed number of edges. -/
abbrev FixedSize (n m : ℕ) := {G : SimpleGraph (Fin n) // G.edgeFinset.card = m}

abbrev Target (b : Profile n) := {H : SimpleGraph (Fin n) // degrees H = b}

def digits (G : SimpleGraph (Fin n)) (i : Fin n) : Fin n :=
  ⟨degrees G i,by simpa [degrees] using G.degree_lt_card_verts i⟩

variable {m : ℕ} (balanced : Balanced b) (size : ∑ i, b i = 2*m)

include size in
theorem fixed_mass (g : FixedSize n m) : ∑ i, degrees g.val i = ∑ i, b i := by
  rw [size]
  exact g.val.sum_degrees_eq_twice_card_edges.trans (congrArg (2 * ·) g.property)

def store (balanced : Balanced b) (size : ∑ i, b i = 2*m) (g : FixedSize n m) :
    Target b × (Fin n → Fin n) :=
  (⟨forward b g.val,degrees_forward balanced (fixed_mass size g)⟩,digits g.val)

def invert (p : Target b × (Fin n → Fin n)) :=
  recover b (fun i => (p.2 i).val) p.1.val

theorem invert_store (g : FixedSize n m) : invert (store balanced size g) = g.val := by
  simp only [invert, store, digits]
  exact recover_forward balanced (fixed_mass size g)

def embedding (balanced : Balanced b) (size : ∑ i, b i = 2*m) :
    FixedSize n m ↪ Target b × (Fin n → Fin n) where
  toFun := store balanced size
  inj' := fun g h eq => Subtype.ext
    ((invert_store balanced size g).symm.trans ((congrArg invert eq).trans
      (invert_store balanced size h)))

theorem image (p : Target b × (Fin n → Fin n)) :
    p ∈ Set.range (store balanced size) ↔
      degrees (invert p) = (fun i => (p.2 i).val) ∧
      ∑ i, (p.2 i).val = 2*m ∧ forward b (invert p) = p.1.val := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [invert_store]
    exact ⟨rfl,(fixed_mass size g).trans size,rfl⟩
  · rintro ⟨deg,total,test⟩
    have edges : (invert p).edgeFinset.card = m := by
      have h : ∑ i, degrees (invert p) i = 2*m := by rw [deg,total]
      change ∑ i, (invert p).degree i = _ at h
      rw [(invert p).sum_degrees_eq_twice_card_edges] at h
      omega
    refine ⟨⟨invert p,edges⟩,Prod.ext (Subtype.ext test) ?_⟩
    exact funext fun i => Fin.ext (congrFun deg i)

end GraphCounting.Wilf.Degrees.Reflection
