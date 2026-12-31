module

public import GraphCounting.Wilf.DegreeGridOffset
public import GraphCounting.Wilf.DegreeCycleCut

/-! # Reading the cycle join in Table 11.1

The side selects one of two consecutive copies of the grid. Reading
the combined digit at the first label checks both entries for agreement
on all subsequent visits to the cycle.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def pairDigit (q : ℕ) (v : Bool × ZMod q) : ℕ :=
  (if v.1 then q else 0) + v.2.val

def readPairDigit (q t : ℕ) : Bool × ℕ :=
  (decide (q ≤ t),if q ≤ t then t-q else t)

def pairConsistent (n q : ℕ) (h : Header) (u : List ℕ) : Bool :=
  gridConsistent n (2*q) h u

def pairAt (n q : ℕ) (h : Header) (u : List ℕ) (i : ℕ) : Bool × Bool × ℕ :=
  let j := gridArrow n h u i
  (j.1,readPairDigit q j.2)

section Alphabet

variable (q : ℕ) [NeZero q]

private theorem readPairDigit_pair (v : Bool × ZMod q) :
    readPairDigit q (pairDigit q v) = (v.1,v.2.val) := by
  rcases v with ⟨_|_,x⟩
  · simp [pairDigit,readPairDigit,(ZMod.val_lt x).not_ge]
  · simp [pairDigit,readPairDigit]

theorem pairDigit_injective : Function.Injective (pairDigit q) := by
  intro v w eq
  have same := congrArg (readPairDigit q) eq
  rw [readPairDigit_pair,readPairDigit_pair] at same
  exact Prod.ext (Prod.mk.inj same).1 (ZMod.val_injective q (Prod.mk.inj same).2)

theorem pairDigit_lt (v : Bool × ZMod q) : pairDigit q v < 2*q := by
  have := ZMod.val_lt v.2
  unfold pairDigit
  split <;> omega

noncomputable def pairAlphabet : (Bool × ZMod q) ≃ Fin (2*q) :=
  Equiv.ofBijective (fun v => ⟨pairDigit q v,pairDigit_lt q v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => pairDigit_injective q (congrArg Fin.val e),by simp [ZMod.card]⟩)

end Alphabet

section Correctness

variable {n q : ℕ} (b : Table.Sides n)

private theorem encoded_take (f : Cycles (Table.rep b.1) → Bool × ZMod q)
    (x : Table.GridAt (2*q) b) (ok : ∀ c, (x c).val = pairDigit q (f c)) (d : ℕ) :
    (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).take d =
      ((Table.cycleWord (Table.rep b.1) f).take d).map (pairDigit q) := by
  simp only [ok,List.map_take,Table.cycleWord,List.map_ofFn]
  rfl

variable [NeZero q]

private theorem pairConsistent_exists (w : List ℕ) :
    pairConsistent n q (header b) w = true ↔
      ∃ f : Cycles (Table.rep b.1) → Bool × ZMod q,
        ((Table.cycleWord (Table.rep b.1) f).take w.length).map (pairDigit q) = w := by
  rw [pairConsistent,gridConsistent_iff]
  constructor
  · rintro ⟨x,hx⟩
    let f := fun c => (pairAlphabet q).symm ⟨(x c).val,ZMod.val_lt _⟩
    have ok (c) : (x c).val = pairDigit q (f c) :=
      congrArg Fin.val ((pairAlphabet q).apply_symm_apply ⟨(x c).val,ZMod.val_lt _⟩).symm
    exact ⟨f,(encoded_take b f x ok _).symm.trans hx⟩
  · rintro ⟨f,hf⟩
    let x : Table.GridAt (2*q) b := fun c => (pairDigit q (f c) : ZMod (2*q))
    have ok (c) : (x c).val = pairDigit q (f c) :=
      (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (pairDigit_lt q _))
    exact ⟨x,(encoded_take b f x ok _).trans hf⟩

theorem pairConsistent_map_iff (u : List (Bool × ZMod q)) :
    pairConsistent n q (header b) (u.map (pairDigit q)) = true ↔
      ∃ f : Cycles (Table.rep b.1) → Bool × ZMod q,
        (Table.cycleWord (Table.rep b.1) f).take u.length = u := by
  simp only [pairConsistent_exists,List.length_map,
    (List.map_injective_iff.mpr (pairDigit_injective q)).eq_iff]

theorem pairConsistent_iff (w : List ℕ) :
    pairConsistent n q (header b) w = true ↔ ∃ u : List (Bool × ZMod q),
      (∃ f : Cycles (Table.rep b.1) → Bool × ZMod q,
        (Table.cycleWord (Table.rep b.1) f).take u.length = u) ∧ u.map (pairDigit q) = w := by
  constructor
  · intro test
    obtain ⟨f,eq⟩ := (pairConsistent_exists b w).mp test
    exact ⟨_,(pairConsistent_map_iff b _).mp (eq.symm ▸ test),eq⟩
  · rintro ⟨u,ok,rfl⟩
    exact (pairConsistent_map_iff b u).mpr ok

theorem pairAt_eq (side : Cycles (Table.rep b.1) → Bool) (x : Table.GridAt q b)
    (d : ℕ) (i : Fin n) :
    let u := ((Table.cycleWord (Table.rep b.1) (fun c => (side c,x c))).take d).map (pairDigit q)
    let c := classOf (Table.rep b.1) i
    let result := pairAt n q (header b) u i.val
    (result.1 = true ↔ c ∈ Table.chosen (Table.rep b.1) d) ∧
      (c ∈ Table.chosen (Table.rep b.1) d → result.2 = (side c,(x c).val)) := by
  let f := fun c => (side c,x c)
  let y : Table.GridAt (2*q) b := fun c => (pairDigit q (f c) : ZMod (2*q))
  have ok (c) : (y c).val = pairDigit q (f c) :=
    (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (pairDigit_lt q _))
  have read := gridArrow_eq b y d i
  simp only [encoded_take b f y ok] at read
  refine ⟨read.1,fun mem => ?_⟩
  exact (congrArg (readPairDigit q) ((read.2 mem).trans (ok _))).trans (readPairDigit_pair q _)

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool}
    {n q i : X → ℕ} {h : X → Header} {u : X → List ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hq : ComputableInPolyTime q src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hu : ComputableInPolyTime u src (encList encUnary))

include hn hq hh hu

theorem pairConsistent_time :
    ComputableInPolyTime (fun x => pairConsistent (n x) (q x) (h x) (u x)) src encBool :=
  gridConsistent_time hn (unary_mul' (const 2) hq) hh hu

theorem pairAt_time (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => pairAt (n x) (q x) (h x) (u x) (i x))
      src (encProd encBool (encProd encBool encUnary)) := by
  have j := gridArrow_time hn hh hu hi
  have high := unary_le' hq j.snd'
  exact j.fst'.prod (high.prod (ite_decide high (unary_sub' j.snd' hq) j.snd'))

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
