module

public import GraphCounting.Wilf.DegreeJoins
public import GraphCounting.Wilf.DegreeWord

/-! # The local division network with degree tests

The two trees meeting at a complete grid and pattern use the same
indices and edge value. The same is true at every subsequent join.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip.Table

open Finset Fourier LocalDivision LocalDivision.Unrestricted
open scoped Classical

variable {n a h : ℕ}

def cycleWord {X : Type} (σ : Equiv.Perm (Fin n)) (f : Cycles σ → X) :=
  List.ofFn (f ∘ classOf σ)

theorem cycleWord_injective {X : Type} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (cycleWord (X := X) σ) := by
  intro f g eq
  funext c
  simpa only [Function.comp_apply,classOf_out] using congrFun (List.ofFn_injective eq) c.out

def gridTree (pos : 0 < n) (a k h : ℕ) :
    Words (Start n a k) (Both n a k h) (ZMod h) (n-1) where
  root := left
  word j := cycleWord (rep j.1.1) j.2.2
  length _ := by rw [cycleWord,List.length_ofFn]; omega
  unique := by
    rintro ⟨b,p,x⟩ ⟨c,q,y⟩ e
    have eq : (⟨b,p⟩ : Start n a k) = ⟨c,q⟩ := (Prod.mk.inj e).1
    cases eq
    have ex : x = y := cycleWord_injective (rep b.1) (Prod.mk.inj e).2
    rw [ex]

def patternTree (n : ℕ) (ha : 0 < a) (k h : ℕ) :
    Words (EmptyAt n h) (Both n a k h) (Letter a) (2*n.choose 2) where
  root := right
  word j := patternWord ha j.2.1.val
  length j := patternWord_length ha j.2.1.val
  unique := by
    rintro ⟨b,p,x⟩ ⟨c,q,y⟩ e
    have eq : (⟨b,x⟩ : EmptyAt n h) = ⟨c,y⟩ := (Prod.mk.inj e).1
    cases eq
    have ep : p = q := Subtype.ext (patternWord_injective ha (Prod.mk.inj e).2)
    rw [ep]

def determinantTree (n h : ℕ) : Words (EmptyAt n h) (Rows n h) (ZMod h) n where
  root := Prod.fst
  word j := List.ofFn j.2
  length _ := List.length_ofFn
  unique := fun _ _ e => Prod.ext (Prod.mk.inj e).1 (List.ofFn_injective (Prod.mk.inj e).2)

def cycleTree (pos : 0 < n) (h : ℕ) :
    Words (Columns n h) (Rows n h) (Bool × ZMod h) (n-1) where
  root := forget
  word j := cycleWord (rep j.1.1.1) (fun c => (j.1.1.2 c,j.1.2 c))
  length _ := by rw [cycleWord,List.length_ofFn]; omega
  unique := by
    rintro ⟨⟨⟨s,b⟩,x⟩,y⟩ ⟨⟨⟨t,d⟩,u⟩,v⟩ e
    have eq : (s,y) = (t,v) := (Prod.mk.inj e).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have same : (fun c => (b c,x c)) = (fun c => (d c,u c)) :=
      cycleWord_injective (rep s) (Prod.mk.inj e).2
    have eb : b = d := funext fun c => (Prod.mk.inj (congrFun same c)).1
    subst d
    have ex : x = u := funext fun c => (Prod.mk.inj (congrFun same c)).2
    rw [ex]

variable [Fact h.Prime] {S : Finset ℕ} {k : ℕ}
    (pos : 0 < n) (ha : 0 < a) (wide : degreeCap n + 2*n < h)
    (hs : ∀ d ∈ S, d < n) (bound : ∀ d ∈ S, min d (n-1-d) ≤ k)

include pos ha wide hs bound in
def calculation : Stage (fun i : Start n a k => (weight a k S i : Base n h))
    (fun _ : Tuple n (ZMod h) => (0 : Base n h)) :=
  let hn : n < h := by omega
  let grid := (gridTree pos a k h).tree (choose_grid a k S hn hs)
  let patterns := (patternTree n ha k h).tree (join_patterns a k S hn)
  let rows := (determinantTree n h).tree (choose_rows k S hn wide)
  let cycles := (cycleTree pos h).tree (join_cycles k S hn)
  let types := (columnWords pos (ZMod h)).tree (join_types k S hn wide hs bound)
  grid.stage.connect (patterns.stage.reverse.connect
    (rows.stage.connect (cycles.stage.reverse.connect types.stage.reverse)))

include pos ha wide hs bound in
def network : Network :=
  Stage.network (Nat.factorial_pos n) (project n.factorial h) (project_one _ _)
    (calculation pos ha wide hs bound) (AddMonoidHom.id _) (weight a k S)
    (fun _ => rfl) (fun _ => rfl)

theorem positions :
    let G := network pos ha wide hs bound
    (Degrees.count n (· ∈ S) : ℤ) = Fintype.card G.Position + ∑ c : G.Copy, G.sign c :=
  (network pos ha wide hs bound).count_positions (total a k S bound)

end GraphCounting.Wilf.Insertion.Strip.Table
