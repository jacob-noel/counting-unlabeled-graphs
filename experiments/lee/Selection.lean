import Decompose
import Transport

/-! # The executable window recursion

A visit charges one unit for itself, one per branch and one per
transporter request. All branches are charged, including those
discarded by the minimum.
-/

namespace Placement

open GraphIso

structure Result where
  word : StrData
  calls : ℕ

abbrev Visit := GensData → List ℕ → StrData → Result

/-- Compare branches on the current positions alone. -/
def key (pts : List ℕ) (x : StrData) : List ℕ := pts.map (get x)

/-- Return the whole transported word. The remaining positions are
needed for the next part of the enclosing call. -/
def pass (n : ℕ) (child : Visit) : List (List ℕ) → GensData → StrData → Result
  | [], _, x => ⟨x,0⟩
  | b :: bs, gs, x =>
    let first := child gs b x
    let next := transport n gs b first.word x
    let tail := pass n child bs next.2 (x.comp next.1)
    ⟨tail.word, 1 + first.calls + tail.calls⟩

def branch (n : ℕ) (child : Visit) (p : Pieces) (x : StrData) (r : PermData) : Result :=
  pass n child p.parts p.gens (x.comp r)

def chooseWord (pts : List ℕ) (rs : List Result) : StrData :=
  ((rs.argmin fun a => key pts a.word).getD ⟨#[],0⟩).word

def combine (n : ℕ) (child : Visit) (p : Pieces) (pts : List ℕ) (x : StrData) : Result :=
  let rs := p.reps.map (branch n child p x)
  ⟨chooseWord pts rs, 1 + (rs.map fun a => 1 + a.calls).sum⟩

/-- The recursion depth is at most the window length. -/
def visit (n : ℕ) : ℕ → Visit
  | 0 => fun _ _ x => ⟨x,1⟩
  | fuel+1 => fun gs pts x =>
      if pts.length ≤ 1 then ⟨x,1⟩
      else combine n (visit n fuel) (cut n gs pts) pts x

variable {n : ℕ} {gs hs : GensData} {pts : List ℕ} {x y : StrData}

structure Moved (i : Input n gs pts) (x z : StrData) (a : PermData × GensData) : Prop where
  valid : a.1.Valid n
  mem : a.1.denote n ∈ gs.denote n
  agrees : Matches (ptsSet n pts) (a.1.denote n) (z.denote n) (x.denote n)
  good : a.2.AllValid n
  group : a.2.denote n = aut i.inv (z.denote n)
  short : a.2.length ≤ n*n

/-- Outside the window the result still agrees with the same group translate. -/
structure Realized (n : ℕ) (gs : GensData) (x z : StrData) : Prop where
  acts : ∃ t ∈ gs.denote n, ∀ i, z.denote n i = x.denote n (t i)
  size : ∀ q, x.Valid n q → z.Valid n q

def Realizes (n : ℕ) (pts : List ℕ) (v : Visit) : Prop :=
  ∀ {gs} (x), Input n gs pts → Realized n gs x (v gs pts x).word

def Stable (n : ℕ) (pts : List ℕ) (v : Visit) : Prop :=
  ∀ {gs hs x y g}, Input n gs pts → Input n hs pts → gs.denote n = hs.denote n →
    g ∈ gs.denote n → Matches (ptsSet n pts) g (StrData.denote n x) (StrData.denote n y) →
    Set.EqOn ((v gs pts x).word.denote n) ((v hs pts y).word.denote n) (ptsSet n pts)

theorem Realized.move (h : Realized n gs x y) (i : Input n gs pts) :
    Moved i x y (transport n gs pts y x) := by
  obtain ⟨g,hg,act⟩ := h.acts
  obtain ⟨a,b,c,d,e,f⟩ := transport_spec (c := y) (x := x) i.valid i.good i.inv
    ⟨g,hg,fun j _ => act j⟩
  exact ⟨a,b,c,d,e,f⟩

theorem Realized.self (n : ℕ) (gs : GensData) (x : StrData) : Realized n gs x x :=
  ⟨⟨1,(gs.denote n).one_mem,fun _ => rfl⟩,fun _ => id⟩

theorem Moved.sub {i : Input n gs pts} {a} (h : Moved i x y a) :
    a.2.denote n ≤ gs.denote n := by
  rw [h.group]
  exact aut_le _ _

theorem key_eq (hw : (WinData.ofPoints n pts).Valid n) :
    key pts x = key pts y ↔ Set.EqOn (x.denote n) (y.denote n) (ptsSet n pts) := by
  rw [key,key,List.map_inj_left]
  exact ⟨fun h i hi => h i hi,fun h i hi => h (show (⟨i,hw.lt i hi⟩ : Fin n) ∈ ptsSet n pts from hi)⟩

theorem chosen {p : Pieces} (h : p.reps ≠ []) (f : PermData → Result) (pts : List ℕ) :
    ∃ r ∈ p.reps, chooseWord pts (p.reps.map f) = (f r).word ∧
      ∀ s ∈ p.reps, key pts (f r).word ≤ key pts (f s).word := by
  unfold chooseWord
  cases e : (p.reps.map f).argmin (fun a => key pts a.word) with
  | none => exact (h (List.map_eq_nil_iff.mp (List.argmin_eq_none.mp e))).elim
  | some a =>
    have mem : a ∈ (p.reps.map f).argmin (fun a => key pts a.word) := e
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.argmin_mem mem)
    exact ⟨r,hr,rfl,fun s hs => le_of_not_gt
      (List.not_lt_of_mem_argmin (f := fun a : Result => key pts a.word)
        (show f s ∈ p.reps.map f from List.mem_map_of_mem hs) mem)⟩

end Placement
