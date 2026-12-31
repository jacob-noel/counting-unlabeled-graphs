module

public import GraphCounting.Wilf.DegreeRowReader
public import GraphCounting.Wilf.DegreePatternGrid
public import GraphCounting.Wilf.DegreeSplitScore

/-! # The determinant split on the prepared network

Each description fixes a complete cycle grid and a proper prefix of
the n+1 row choices. Row choices are independent, so the only tests
on their prefix concern its length and the range of its entries.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

def rowDigits (q : ℕ) (w : List ℕ) := w.all fun j => decide (j < q)

theorem rowDigits_iff {q : ℕ} [NeZero q] (w : List ℕ) :
    rowDigits q w = true ↔ ∃ u : List (ZMod q), u.map ZMod.val = w := by
  simp only [rowDigits,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro bound
    refine ⟨w.map (fun j : ℕ => (j : ZMod q)),?_⟩
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id w)
    intro j hj
    exact (ZMod.val_natCast q j).trans (Nat.mod_eq_of_lt (bound j hj))
  · rintro ⟨u,rfl⟩ j h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact ZMod.val_lt t

def rowScore (z : Prepared) (h : Header) (xs w : List ℕ) (i : ℕ) : ℤ :=
  let n := z.1.length
  let q := Fourier.Machine.H n
  if fullGrid n q h xs && decide (w.length ≤ n) && rowDigits q w then
    splitScore n q (rowResidue n z.2.1 z.1 h xs) w i
  else 0

theorem rowDigits_time {X : Type} {src : X ↪ List Bool} {q : X → ℕ} {w : X → List ℕ}
    (hq : ComputableInPolyTime q src encUnary)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => rowDigits (q x) (w x)) src encBool :=
  allWithInput hw (unary_lt' (snd src encUnary) (hq.comp (fst src encUnary)))

theorem rowScore_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared} {h : X → Header}
    {xs w : X → List ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => rowScore (z x) (h x) (xs x) (w x) (i x))
      src encIntBin := by
  have n := length_bits.comp hz.fst'
  have q := Fourier.Machine.grid_time.comp n
  have valid := bool_and' (bool_and' (fullGrid_time n q hh hx) (unary_le' hw.length_list' n))
    (rowDigits_time q hw)
  refine valid.ite (splitScore_time n q ?_ hw hi) (const 0)
  have x := fst src (encList encUnary)
  exact rowResidue_time (n.comp x) (hz.snd'.fst'.comp x) (hz.fst'.comp x)
    (hh.comp x) (hx.comp x) (snd _ _)

namespace RowSplit

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

abbrev tree :=
  (Table.determinantTree bits.length (Fourier.Machine.H bits.length)).tree
    (Table.choose_rows k (allowedSet bits) PatternJoin.largeGrid p.grid.1)

def node (v : (tree p).stage.Node) : p.network.Node := .inr (.inr (.inl v))

def address {n q : ℕ} (t : Table.EmptyAt n q × List (ZMod q)) :
    Table.Sides n × List ℕ × List ℕ :=
  (t.1.1,gridIndices t.1.2,t.2.map ZMod.val)

theorem address_injective {n q : ℕ} [NeZero q] :
    Function.Injective (address (n := n) (q := q)) := by
  rintro ⟨⟨b,x⟩,u⟩ ⟨⟨c,y⟩,w⟩ e
  have root : b = c := (Prod.mk.inj e).1
  subst c
  have data := Prod.mk.inj (Prod.mk.inj e).2
  have pts : x = y := gridIndices_injective b data.1
  have digits : u = w := List.map_injective_iff.mpr (ZMod.val_injective q) data.2
  rw [pts,digits]

def key (v : (tree p).stage.Node) := address ((tree p).label v)

theorem key_injective : Function.Injective (key p) :=
  address_injective.comp (tree p).unique

theorem excess (v : (tree p).stage.Node) :
    p.network.excess (node p v) =
      (Table.determinantTree bits.length (Fourier.Machine.H bits.length)).difference
        (Table.row k (allowedSet bits) PatternJoin.largeGrid)
        (fun t => ((Fourier.project bits.length.factorial _ t).val : ℤ)) ((tree p).label v) := by
  unfold node SignedInput.network Table.network
  erw [Stage.network_excess]
  unfold Table.calculation
  erw [Stage.excess_right,Stage.excess_right,Stage.excess_left]
  exact (tree p).excess _ (by simp) v

end RowSplit

end GraphCounting.Wilf.Degrees.Reserve.Machine
