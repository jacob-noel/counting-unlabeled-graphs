module

public import GraphCounting.Wilf.DegreePatternStage
public import GraphCounting.Wilf.DegreeGridPrefix

/-! # Validating the full grid of the pattern join

At the join, every cycle has a grid point. Check the length and use
the same consistency test as during the split. A successful check
determines one assignment, so there is no choice of completion left
when the reader tests the pattern and copy indices.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def fullGrid (n q : ℕ) (h : Header) (xs : List ℕ) : Bool :=
  decide (xs.length = n) && gridConsistent n q h xs

def checkedPatternScore (z : Prepared) (h : Header) (xs : List ℕ) (q : ℕ × ℕ) (i : ℕ) : ℤ :=
  let n := z.1.length
  if fullGrid n (Fourier.Machine.H n) h xs then patternScore z h xs q i else 0

section Time

variable {X : Type} {src : X ↪ List Bool} {h : X → Header} {xs : X → List ℕ}

theorem fullGrid_time {n q : X → ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => fullGrid (n x) (q x) (h x) (xs x)) src encBool :=
  bool_and' (decide_eq' hx.length_list' hn) (gridConsistent_time hn hq hh hx)

theorem checkedPatternScore_time {z : X → Prepared} {q : X → ℕ × ℕ} {i : X → ℕ}
    (hz : ComputableInPolyTime z src encPrepared) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hq : ComputableInPolyTime q src encPrefixCode) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => checkedPatternScore (z x) (h x) (xs x) (q x) (i x))
      src encIntBin := by
  have n := length_bits.comp hz.fst'
  exact (fullGrid_time n (grid_time.comp n) hh hx).ite (patternScore_time hz hh hx hq hi) (const 0)

end Time

section Grid

variable {n q : ℕ} [NeZero q] (b : Table.Sides n)

theorem gridIndices_injective : Function.Injective (gridIndices (q := q) (b := b)) := by
  intro x y same
  have vals := Table.cycleWord_injective (Table.rep b.1) same
  exact funext fun c => ZMod.val_injective q (congrFun vals c)

theorem fullGrid_iff (xs : List ℕ) :
    fullGrid n q (header b) xs = true ↔ ∃ x : Table.GridAt q b, gridIndices x = xs := by
  rw [fullGrid,Bool.and_eq_true,decide_eq_true_eq,gridConsistent_iff]
  have len (x : Table.GridAt q b) : (gridIndices x).length = n := by
    rw [gridIndices,Table.cycleWord,List.length_ofFn]
  constructor
  · rintro ⟨size,x,eq⟩
    change (gridIndices x).take xs.length = xs at eq
    rw [size.trans (len x).symm,List.take_length] at eq
    exact ⟨x,eq⟩
  · rintro ⟨x,rfl⟩
    exact ⟨len x,x,List.take_length⟩

end Grid

namespace PatternJoin

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)
    (b : Table.Sides bits.length)

theorem checkedPatternScore_copy (x : Table.GridAt (Fourier.Machine.H bits.length) b)
    (xs : List ℕ) (grid : gridIndices x = xs) (v : (preparedTree bits k).stage.Node)
    (q : ℕ × ℕ) (eq : key v = (⟨b,x⟩,q)) (i : Fin (p.network.carry (preparedNode p v)).natAbs) :
    checkedPatternScore (bits,k,0) (header b) xs q i.val =
      p.network.sign ⟨preparedNode p v,i⟩ := by
  have valid := (fullGrid_iff b xs).mpr ⟨x,grid⟩
  dsimp only [checkedPatternScore]
  rw [ite_eq_left valid,← grid,patternScore_copy p b x v q eq i]

theorem checkedPatternScore_invalid (xs : List ℕ) (q : ℕ × ℕ) (i : ℕ)
    (bad : ¬∃ x : Table.GridAt (Fourier.Machine.H bits.length) b, gridIndices x = xs ∧
      ∃ v : (preparedTree bits k).stage.Node, key v = (⟨b,x⟩,q) ∧
        i < (p.network.carry (preparedNode p v)).natAbs) :
    checkedPatternScore (bits,k,0) (header b) xs q i = 0 := by
  dsimp only [checkedPatternScore]
  split
  next valid =>
    obtain ⟨x,grid⟩ := (fullGrid_iff b xs).mp valid
    rw [← grid]
    exact patternScore_invalid p b x q i (fun hit => bad ⟨x,grid,hit⟩)
  next => rfl

end PatternJoin

end GraphCounting.Wilf.Degrees.Reserve.Machine
