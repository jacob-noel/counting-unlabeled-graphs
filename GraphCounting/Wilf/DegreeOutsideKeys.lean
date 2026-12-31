module

public import GraphCounting.Wilf.DegreeCellTest
public import GraphCounting.Wilf.DegreeOrbitOrderTime
public import GraphCounting.Wilf.DegreeWeightMarks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Listing and reading the outside bits of a pattern

Scan the upper triangle by key, retaining the first pair of each orbit
unless it lies in a strip. The adjacency bit at that pair is precisely
the bit shared by the entire orbit.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

def outsideKeys (n a : ℕ) (h : Header) : List ℕ :=
  (List.range (n*n)).filter fun k =>
    orbitFirst n h (k / n) (k % n) && !inStrip n a h (k / n) (k % n)

def outsideBit (n : ℕ) (G : Board) (key : ℕ) : Bool :=
  Reflection.Machine.read G (key / n) (key % n)

section Correctness

open scoped Classical
variable {n a : ℕ} (b : Table.Sides n)

private theorem outside_iff (a : ℕ) (o : PairOrbit (Table.rep b.1)) :
    (!inStrip n a (header b) (orbitCode o / n) (orbitCode o % n)) = true ↔
      o ∉ Set.range (cellOrbit (side := b.2) (a := a)) := by
  obtain ⟨i,j,lt,same,qi,rj⟩ := orbitCode_endpoints o
  rw [qi,rj,← same,← inStrip_iff b a lt.ne]
  simp

theorem outsideKeys_eq (a : ℕ) :
    outsideKeys n a (header b) =
      ((univ : Finset (Outside b.2 a)).image (fun o => orbitCode o.val)).sort (· ≤ ·) := by
  apply (List.pairwise_lt_range.filter _).eq_of_mem_iff (sortedLT_sort _).pairwise
  intro k
  simp only [List.mem_filter,List.mem_range,Bool.and_eq_true,orbitFirst_key_iff b,
    mem_sort,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨o,rfl⟩,h⟩
    exact ⟨⟨o,(outside_iff b a o).mp h⟩,rfl⟩
  · rintro ⟨o,rfl⟩
    exact ⟨orbitCode_lt o.val,⟨o.val,rfl⟩,(outside_iff b a o.val).mpr o.property⟩

theorem outsideBit_eq {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    (R : Record side a) (o : Outside side a) :
    outsideBit n (matrixOf R) (orbitCode o.val) = decide (R.1.2 o) := by
  obtain ⟨i,j,lt,same,qi,rj⟩ := orbitCode_endpoints o.val
  rw [outsideBit,qi,rj,matrixOf,read_board,decide_eq_decide]
  change orbitBits (realize side a R) (pairClass σ i j lt.ne) ↔ _
  rw [same,orbit_bits,bits_outside]

end Correctness

variable {X : Type} {src : X ↪ List Bool} {n a key : X → ℕ} {h : X → Header} {G : X → Board}

theorem outsideKeys_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader) :
    ComputableInPolyTime (fun x => outsideKeys (n x) (a x) (h x)) src (encList encUnary) := by
  apply filterWithInput (range.comp (unary_mul' hn hn))
  have p := fst src encUnary
  have i := unary_div' (snd src encUnary) (hn.comp p)
  have j := unary_mod' (snd src encUnary) (hn.comp p)
  exact bool_and' (orbitFirst_time (hn.comp p) (hh.comp p) i j)
    (bool_not.comp (inStrip_time (hn.comp p) (ha.comp p) (hh.comp p) i j))

theorem outsideBit_time (hn : ComputableInPolyTime n src encUnary)
    (hG : ComputableInPolyTime G src encBoard) (hkey : ComputableInPolyTime key src encUnary) :
    ComputableInPolyTime (fun x => outsideBit (n x) (G x) (key x)) src encBool :=
  read_time hG (unary_div' hkey hn) (unary_mod' hkey hn)

end GraphCounting.Wilf.Degrees.Reserve.Machine
