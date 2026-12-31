module

public import GraphCounting.Wilf.DegreeReflectionAlgorithm

/-! # Checking negative visits in the reverse sweep

Each nonidle move must find its negative level at some prefix of the
current board. The failure flag persists through the remaining moves.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

def hit (n : ℕ) (m : Move) (B : Board) : Bool :=
  if m.1 < n ∧ m.2.1 < n then decide (crossing n B m.1 m.2.1 (-(m.2.2 : ℤ)) ≤ n)
  else true

def checkedStep (n : ℕ) (b d : List ℕ) (s : Bool × Board) (k : ℕ) : Bool × Board :=
  (s.1 && hit n (choose n b ((tick n b)^[k] d)) s.2, backStep n b d s.2 k)

def checkedRestore (n : ℕ) (b d : List ℕ) (B : Board) : Bool × Board :=
  (List.range (n-1)).reverse.foldl (checkedStep n b d) (true,B)

def visits (n : ℕ) (b d : List ℕ) (B : Board) : Bool :=
  (checkedRestore n b d B).1

theorem checkedRestore_snd (n : ℕ) (b d : List ℕ) (B : Board) :
    (checkedRestore n b d B).2 = restore n b d B := by
  have same (L : List ℕ) (s : Bool × Board) :
      (L.foldl (checkedStep n b d) s).2 = L.foldl (backStep n b d) s.2 := by
    induction L generalizing s with
    | nil => rfl
    | cons k L ih => exact ih (checkedStep n b d s k)
  exact same _ (true,B)

/-- If no prefix attains the requested level, the sentinel is n+1. -/
theorem crossing_missing (n : ℕ) (B : Board) (u v : ℕ) (c : ℤ)
    (absent : ∀ k ≤ n, prefixSum n B u v k ≠ c) : crossing n B u v c = n+1 := by
  have empty : ((List.range (n+1)).filter fun k => decide (prefixSum n B u v k = c)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨le,eq⟩ := List.mem_filter.mp hk
    exact absent k (Nat.le_of_lt_succ (List.mem_range.mp le)) (of_decide_eq_true eq)
  rw [crossing,first,empty]
  rfl

theorem hit_iff (n : ℕ) (m : Move) (B : Board) (valid : m.1 < n ∧ m.2.1 < n) :
    hit n m B = true ↔ ∃ k ≤ n, prefixSum n B m.1 m.2.1 k = -(m.2.2 : ℤ) := by
  rw [hit,ite_eq_left valid,decide_eq_true_eq]
  constructor
  · intro ok
    by_contra! absent
    rw [crossing_missing _ _ _ _ _ absent] at ok
    exact (Nat.not_succ_le_self n) ok
  · rintro ⟨k,hk,h⟩
    exact Nat.le_of_lt_succ (first_spec (n := n+1)
      (p := fun k => prefixSum n B m.1 m.2.1 k = -(m.2.2 : ℤ))
      ⟨k,Nat.lt_succ_of_le hk,h⟩).1

variable {n : ℕ} {b : Profile n} {G : SimpleGraph (Fin n)}
    (balanced : Balanced b) (mass : ∑ i, degrees G i = ∑ i, b i)

include balanced mass

open scoped Classical in
private theorem hit_inverse :
    hit n (move b (degrees G)) (board (advance b G)) = true := by
  by_cases eq : degrees G = b
  · simp [eq, move_idle, hit]
  obtain ⟨u,v,c,step,h⟩ := move_exists mass eq
  have pos := Int.natCast_pos.mpr h.positive
  have gap : (c : ℤ) ≤ (G.degree u : ℤ) - G.degree v := h.gap balanced
  rw [advance,step,act,dite_eq_left (And.intro u.isLt v.isLt),
    hit,ite_eq_left (And.intro u.isLt v.isLt),decide_eq_true_eq]
  change crossing n (board (transfer G u v c)) u.val v.val (-(c : ℤ)) ≤ n
  rw [crossing_eq,visit_inverse h.distinct pos gap]
  exact (visit_spec h.distinct pos gap).1

variable (hb : ∀ i, b i ≤ n)
include hb

private theorem reverse_stages (k : ℕ) :
    (List.range k).reverse.foldl (checkedStep n (List.ofFn b) (List.ofFn (degrees G)))
      (true,board ((advance b)^[k] G)) = (true,board G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : ∀ i, degrees G i ≤ n := fun i => (Reflection.digits G i).isLt.le
    have total : ∑ i, degrees ((advance b)^[k] G) i = ∑ i, b i := by
      rw [stage_degrees balanced mass]
      exact schedule_mass mass k
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,Function.iterate_succ_apply' (advance b)]
    simp only [checkedStep,backStep,ticks_eq mass hb hd,choose_eq,← stage_degrees balanced mass,
      hit_inverse balanced total,perform_eq,advance_inverse balanced total]
    exact ih

theorem visits_forward :
    visits n (List.ofFn b) (List.ofFn (degrees G)) (board (forward b G)) = true :=
  congrArg Prod.fst (reverse_stages balanced mass hb (n-1))

end GraphCounting.Wilf.Degrees.Reflection.Machine
