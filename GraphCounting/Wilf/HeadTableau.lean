module

public import GraphCounting.Wilf.HeadPrefix

/-! # Deterministic histories with two prescribed top populations

The finite tests do not use the side length or the two populations.
The centres of a row determine the full next row. The unique head has
time to reach at most the last column, so no transition reads past it.
-/

@[expose] public section

namespace GraphCounting.Wilf.HeadWindow

open Sweep Windows Tiles Finset

structure Machine (Q Γ : Type) where
  init : Bool → Option Bool → Γ
  start : Q
  accept : Q
  rule : Rule Q Γ

namespace Machine

variable {Q Γ : Type} (M : Machine Q Γ) {m n b : ℕ}

def read := scan M.init M.start

def rules : Windows.Rules (Letter Q Γ) where
  site i j w := (i.first → top j w) ∧
    (i.last → ∀ q, (M.read w.2.1).1 = some q → q = M.accept)
  step w a := ∃ s, a = .inr s ∧ stepTest M.rule (project M.read w) s

def config (x : List Bool) (t : ℕ) : Config Q Γ :=
  run M.rule ⟨M.start, 0, fun i => M.init (decide (i=0)) x[i]?⟩ t

def history (n : ℕ) (x : List Bool) : Square m (Letter Q Γ) :=
  fun i j => if i.val = 0 then firstRow Q Γ n x j else .inr (row (M.config x i.val) j)

theorem head_fit (x : List Bool) (i : Fin m) : (M.config x i.val).head < m := by
  unfold config
  apply lt_of_le_of_lt (run_head_le _ _ _)
  simp

theorem read_history (n : ℕ) (x : List Bool) (i j : Fin m) :
    M.read (M.history n x i j) = row (M.config x i.val) j := by
  by_cases h : i.val = 0
  · simp [history, h, firstRow, read, scan, config, row]
  · rw [history, ite_eq_right h]
    rfl

theorem transition (n : ℕ) (x : List Bool) {i i' : Fin m} (e : i.val + 1 = i'.val)
    (j : Fin m) (a : Letter Q Γ) :
    M.rules.step (window (M.history n x i) j) a ↔ a = M.history n x i' j := by
  have next : step M.rule (M.config x i.val) = M.config x i'.val := by
    rw [config, config, ← e, run_succ]
  simp only [rules, project_window, read_history, stepTest_iff M.rule _ (M.head_fit x i), next]
  rw [history, ite_eq_right (by omega : i'.val ≠ 0)]
  simp

theorem unique {x : List Bool} {A : Square m (Letter Q Γ)} (valid : Tableau M.rules 0 A)
    (z : Fin m) (hz : z.val = 0) (start : A z = firstRow Q Γ n x) :
    A = M.history n x := by
  funext i
  refine axis_induction (fun i => A i = M.history n x i) ?_ ?_ i
  · intro j hj
    rw [show j = z from Fin.ext (hj.trans hz.symm), start]
    funext l
    simp [history, hz]
  · intro j j' e ih
    funext l
    have h := valid.step j j' l e
    rw [ih, M.transition n x e] at h
    exact h

/-- One state occurs on the bottom row. Its acceptance is the only
constraint not already forced by the initial word and the transition. -/
theorem history_iff (hm : 0 < m) (n : ℕ) (x : List Bool) :
    Tableau M.rules 0 (M.history (m := m) n x) ↔ (M.config x (m-1)).state = M.accept := by
  constructor
  · intro h
    let i : Fin m := ⟨m-1, by omega⟩
    let j : Fin m := ⟨(M.config x i.val).head, M.head_fit x i⟩
    apply (h.site i j).2 (by simp [boundary, i, Nat.sub_add_cancel hm])
    change (M.read (M.history n x i j)).1 = some (M.config x i.val).state
    rw [read_history, row]
    simp [j]
  · intro accept
    constructor
    · intro i j
      constructor
      · intro first
        have h : i.val = 0 := of_decide_eq_true first
        have eq : M.history n x i = firstRow Q Γ n x := by
          funext l
          simp [history, h]
        rw [eq]
        exact firstRow_top n x j
      · intro last q state
        have h : i.val + 1 = m := of_decide_eq_true last
        change (M.read (M.history n x i j)).1 = some q at state
        rw [read_history, row] at state
        have same : i.val = m-1 := by omega
        simp only [same, accept] at state
        split at state
        · exact (Option.some.inj state).symm
        · contradiction
    · exact fun _ _ j e => (M.transition n x e j _).mpr rfl

def inputMark (i : Mark) (_ : Mark) (a : Letter Q Γ) := i.first && unary a

def witnessMark (i : Mark) (_ : Mark) (a : Letter Q Γ) := i.first && (bit a).isSome

def valid (n b : ℕ) (A : Square m (Letter Q Γ)) : Prop :=
  Tableau M.rules 0 A ∧ population 0 inputMark A = n ∧ population 0 witnessMark A = b

theorem history_counts (hm : 0 < m) (hn : n ≤ m) {x : List Bool} (hx : x.length ≤ m) :
    population 0 inputMark (M.history (m := m) n x) = n ∧
      population 0 witnessMark (M.history (m := m) n x) = x.length := by
  let z : Fin m := ⟨0, hm⟩
  unfold inputMark witnessMark
  rw [population_first _ _ unary z rfl, population_first _ _ (fun a => (bit a).isSome) z rfl]
  simp [history, z, firstRow, bit, unary, prefix_count hn, prefix_count hx]

theorem exists_word (hm : 0 < m) (hb : b ≤ m) {A : Square m (Letter Q Γ)}
    (ok : M.valid n b A) : ∃ v : Fin b → Bool, A = M.history n (List.ofFn v) := by
  obtain ⟨h, length, bits⟩ := ok
  let z : Fin m := ⟨0, hm⟩
  unfold inputMark at length
  unfold witnessMark at bits
  rw [population_first _ _ unary z rfl] at length
  rw [population_first _ _ (fun a => (bit a).isSome) z rfl] at bits
  have begins (j : Fin m) := (h.site z j).1 (by simp [boundary, z])
  obtain ⟨v, start⟩ := read_firstRow hb begins length bits
  exact ⟨v, M.unique h z rfl start⟩

theorem count (hm : 0 < m) (hn : n ≤ m) (hb : b ≤ m)
    {v : List Bool → Bool}
    (verdict : ∀ x : List Bool, x.length = b →
      ((M.config x (m-1)).state = M.accept ↔ v x = true)) :
    Nat.card {A : Square m (Letter Q Γ) // M.valid n b A} = (Prefix.accepted v b).card := by
  let W := ↥(Prefix.accepted v b)
  let H := {A : Square m (Letter Q Γ) // M.valid n b A}
  have iff (w : Fin b → Bool) : M.valid n b (M.history (m := m) n (List.ofFn w)) ↔
      w ∈ Prefix.accepted v b := by
    have len : (List.ofFn w).length = b := List.length_ofFn
    have counts := M.history_counts hm hn (len.le.trans hb)
    rw [valid, M.history_iff hm, verdict _ len, counts.1, counts.2, len]
    simp [Prefix.accepted]
  let realize : W → H := fun w => ⟨M.history n (List.ofFn w.val), (iff w.val).mpr w.property⟩
  have inj : Function.Injective realize := by
    intro a b eq
    let z : Fin m := ⟨0, hm⟩
    have topEq := congrFun (congrArg Subtype.val eq) z
    apply Subtype.ext
    apply firstRow_injective (Q := Q) (Γ := Γ) (n := n) hb
    funext j
    simpa [realize, history, z] using congrFun topEq j
  have onto : Function.Surjective realize := by
    rintro ⟨A, h⟩
    obtain ⟨w, rfl⟩ := M.exists_word hm hb h
    exact ⟨⟨w, (iff w).mp h⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective realize ⟨inj, onto⟩).symm]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

def inputTile (i j : Mark) (w : Triple (Letter Q Γ)) := inputMark i j w.2.1

def witnessTile (i j : Mark) (w : Triple (Letter Q Γ)) := witnessMark i j w.2.1

theorem grid_count (hm : 0 < m) (hn : n ≤ m) (hb : b ≤ m)
    {v : List Bool → Bool}
    (verdict : ∀ x : List Bool, x.length = b →
      ((M.config x (m-1)).state = M.accept ↔ v x = true)) :
    Nat.card {A : Square m (Triple (Letter Q Γ)) // Grid (tiles M.rules) 0 A ∧
      population 0 inputTile A = n ∧ population 0 witnessTile A = b} =
      (Prefix.accepted v b).card := by
  refine Eq.trans ?_ (M.count hm hn hb verdict)
  exact Nat.card_congr (constrainedEquiv M.rules 0 m
    (fun A => population 0 inputMark A = n ∧ population 0 witnessMark A = b)).symm

end Machine
end GraphCounting.Wilf.HeadWindow
