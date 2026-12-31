module

public import GraphCounting.Wilf.DegreePatternReader
public import GraphCounting.Wilf.DegreeCopyFields

/-! # The pattern join on the prepared network

The order fixes the coefficient ring. The oriented degree mask fixes
the filters and the two supplied indices name a proper prefix. Here
the header and grid are fixed, while the depth, rank and copy index
are arbitrary.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def patternScore (z : Prepared) (h : Header) (xs : List ℕ) (p : ℕ × ℕ) (i : ℕ) : ℤ :=
  let n := z.1.length
  let k := z.2.1
  let a := blockSize n k
  joinScore n a k h (patternResidue n a k z.1 h xs) p i

theorem patternScore_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared} {h : X → Header}
    {xs : X → List ℕ} {p : X → ℕ × ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hp : ComputableInPolyTime p src encPrefixCode) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => patternScore (z x) (h x) (xs x) (p x) (i x))
      src encIntBin := by
  have n := length_bits.comp hz.fst'
  have k := hz.snd'.fst'
  have a := blockSize_poly n k
  apply joinScore_time n a k hh _ hp hi
  have x := fst src (encList encUnary)
  exact patternResidue_time (n.comp x) (a.comp x) (k.comp x) (hz.fst'.comp x)
    (hh.comp x) (hx.comp x) (snd _ _)

namespace PatternJoin

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

theorem largeGrid : bits.length < Fourier.Machine.H bits.length :=
  (Nat.le_max_right 2 _).trans_lt (large _)

abbrev preparedTree (bits : List Bool) (k : ℕ) :=
  tree (positive bits.length k) (largeGrid (bits := bits)) k (allowedSet bits)

def preparedNode (v : (preparedTree bits k).stage.Node) : p.network.Node :=
  node (positive bits.length k) largeGrid (by have := p.order; omega) p.grid.1
    (fun _ e => Ready.lt e) p.bound v

def key (v : (preparedTree bits k).stage.Node) :=
  address (positive bits.length k) largeGrid (k := k) (S := allowedSet bits) v

theorem key_injective :
    Function.Injective (key (bits := bits) (k := k)) :=
  address_injective _ _

variable (b : Table.Sides bits.length) (x : Table.GridAt (Fourier.Machine.H bits.length) b)

theorem patternScore_copy (v : (preparedTree bits k).stage.Node) (q : ℕ × ℕ)
    (eq : key v = (⟨b,x⟩,q)) (i : Fin (p.network.carry (preparedNode p v)).natAbs) :
    patternScore (bits,k,0) (header b) (gridIndices x) q i.val =
      p.network.sign ⟨preparedNode p v,i⟩ :=
  score_copy _ largeGrid (by have := p.order; omega) p.grid.1 (fun _ e => Ready.lt e) p.bound
    b x _ (readsProduct _ b (actual p.order) (positive _ _) k bits rfl x) v q eq i

theorem patternScore_invalid (q : ℕ × ℕ) (i : ℕ)
    (bad : ¬∃ v : (preparedTree bits k).stage.Node, key v = (⟨b,x⟩,q) ∧
      i < (p.network.carry (preparedNode p v)).natAbs) :
    patternScore (bits,k,0) (header b) (gridIndices x) q i = 0 :=
  score_invalid _ largeGrid (by have := p.order; omega) p.grid.1 (fun _ e => Ready.lt e) p.bound
    b x _ (readsProduct _ b (actual p.order) (positive _ _) k bits rfl x) q i bad

end PatternJoin

end GraphCounting.Wilf.Degrees.Reserve.Machine
