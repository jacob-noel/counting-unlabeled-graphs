module

public import GraphCounting.Wilf.DegreeSplitScore

/-! # Reading the first split in Table 11.1

A node fixes a retained pattern and a proper prefix of the grid word.
The rank restores the standard realization. The prefix is checked
against the cycles before taking the difference of the edge values.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

def gridScore (z : Prepared) (h : Header) (r : ℕ) (u : List ℕ) (i : ℕ) : ℤ :=
  let n := z.1.length
  let q := Fourier.Machine.H n
  let a := blockSize n z.2.1
  let data := readPattern n a z.2.1 h r
  if data.1 && decide (u.length < n) && gridConsistent n q h u then
    splitScore n q (gridResidue n a z.1 h data.2) u i
  else 0

theorem gridScore_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared} {h : X → Header}
    {r : X → ℕ} {u : X → List ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared) (hh : ComputableInPolyTime h src encHeader)
    (hr : ComputableInPolyTime r src encNat) (hu : ComputableInPolyTime u src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => gridScore (z x) (h x) (r x) (u x) (i x))
      src encIntBin := by
  have n := length_bits.comp hz.fst'
  have k := hz.snd'.fst'
  have a := blockSize_poly n k
  have q := Fourier.Machine.grid_time.comp n
  have data := readPattern_time n a k hh hr
  have valid := bool_and' (bool_and' data.fst' (unary_lt' hu.length_list' n))
    (gridConsistent_time n q hh hu)
  refine valid.ite (splitScore_time n q ?_ hu hi) (const 0)
  have x := fst src (encList encUnary)
  exact gridResidue_time (n.comp x) (a.comp x) (hz.fst'.comp x)
    (hh.comp x) (data.snd'.comp x) (snd _ _)

namespace GridSplit

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

include p in
theorem order : 0 < bits.length := by
  have := p.order
  omega

abbrev tree :=
  (Table.gridTree (order p) (blockSize bits.length k) k (Fourier.Machine.H bits.length)).tree
    (Table.choose_grid _ _ (allowedSet bits) PatternJoin.largeGrid (fun _ e => Ready.lt e))

def node (v : (tree p).stage.Node) : p.network.Node := .inl v

def address {n k q : ℕ} (t : Table.Start n (blockSize n k) k × List (ZMod q)) :
    Table.Sides n × ℕ × List ℕ :=
  (t.1.1,(patternRank t.1.1 (positive n k) k t.1.2).val,t.2.map ZMod.val)

theorem address_injective {n k q : ℕ} [NeZero q] :
    Function.Injective (address (n := n) (k := k) (q := q)) := by
  rintro ⟨⟨b,P⟩,u⟩ ⟨⟨c,Q⟩,w⟩ e
  have root : b = c := (Prod.mk.inj e).1
  subst c
  have data := Prod.mk.inj (Prod.mk.inj e).2
  have pat : P = Q := (patternRank b (positive _ _) k).injective (Fin.ext data.1)
  have digits : u = w := List.map_injective_iff.mpr (ZMod.val_injective q) data.2
  rw [pat,digits]

def key (v : (tree p).stage.Node) := address ((tree p).label v)

theorem key_injective : Function.Injective (key p) :=
  address_injective.comp (tree p).unique

theorem excess (v : (tree p).stage.Node) :
    p.network.excess (node p v) =
      (Table.gridTree (order p) (blockSize bits.length k) k (Fourier.Machine.H bits.length)).difference
        (Table.split _ _ (allowedSet bits) PatternJoin.largeGrid)
        (fun t => ((Fourier.project bits.length.factorial _ t).val : ℤ)) ((tree p).label v) := by
  unfold node SignedInput.network Table.network
  erw [Stage.network_excess]
  unfold Table.calculation
  erw [Stage.excess_left]
  exact (tree p).excess _ (by simp) v

end GridSplit

end GraphCounting.Wilf.Degrees.Reserve.Machine
