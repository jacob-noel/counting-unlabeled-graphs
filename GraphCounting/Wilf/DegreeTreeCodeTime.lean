module

public import GraphCounting.Wilf.DegreeTreeCode
public import GraphCounting.Wilf.DegreePrefixCountTime

/-! # Time and space for the two pattern fields of Lemma 11.1

During the grid split a rank names a complete word. The pattern join
also records the depth. At depth zero the rank is omitted. The running
time uses binary ranks throughout the successive choices.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def patternWidth (n a k : ℕ) (h : Header) : ℕ :=
  (countPrefix n a k h [] - 1).size

def completeWord (n a k : ℕ) (h : Header) (r : ℕ) : List ℕ :=
  unrank (countPrefix n a k h) (4+a*a) (2*n.choose 2+1) r

section Time

variable {X : Type} {src : X ↪ List Bool} {n a k r : X → ℕ}
    {h : X → Header} {u : X → List ℕ} {p : X → ℕ × ℕ}
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader)

include hn ha hk hh

theorem patternWidth_time :
    ComputableInPolyTime (fun x => patternWidth (n x) (a x) (k x) (h x)) src encUnary :=
  binary_size.comp (binary_sub' (countPrefix_time hn ha hk hh (const [])) (const 1))

private theorem counts_time :
    ComputableInPolyTime (fun y : X × List ℕ =>
      countPrefix (n y.1) (a y.1) (k y.1) (h y.1) y.2)
      (encProd src (encList encUnary)) encNat := by
  have q := fst src (encList encUnary)
  exact countPrefix_time (hn.comp q) (ha.comp q) (hk.comp q) (hh.comp q) (snd _ _)

theorem treeCode_time (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => treeCode (n x) (a x) (k x) (h x) (u x))
      src encPrefixCode :=
  prefixCode_time (count := fun x => countPrefix (n x) (a x) (k x) (h x))
    (counts_time hn ha hk hh) hu

theorem completeWord_time (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => completeWord (n x) (a x) (k x) (h x) (r x))
      src (encList encUnary) :=
  unrank_time (count := fun x => countPrefix (n x) (a x) (k x) (h x))
    (counts_time hn ha hk hh) (unary_add' (const 4) (unary_mul' ha ha))
    (unary_add' (unary_mul' (const 2) (Binomial.length_time hn)) (const 1)) hr

theorem treeRead_time (hp : ComputableInPolyTime p src encPrefixCode) :
    ComputableInPolyTime (fun x => treeRead (n x) (a x) (k x) (h x) (p x))
      src (encProd encBool (encList encUnary)) := by
  have depth := unary_mul' (const 2) (Binomial.length_time hn)
  have decoded := readPrefix_time (count := fun x => countPrefix (n x) (a x) (k x) (h x))
    (counts_time hn ha hk hh) (unary_add' (const 4) (unary_mul' ha ha))
    (unary_add' depth (const 1)) hp
  exact (bool_and' (unary_le' hp.fst' depth) decoded.fst').prod decoded.snd'

end Time

open scoped Classical

variable {n a k r : ℕ} (b : Table.Sides n) (ha : 0 < a)

include ha in
theorem patternWidth_eq (k : ℕ) :
    patternWidth n a k (header b) = (Fintype.card (Table.Retained a k b)-1).size := by
  rw [patternWidth,countPrefix_eq b ha,prefixCountAt_empty]

theorem patternWidth_le (hk : 0 < k) (mid : 2*k ≤ n-1) (ok : fits n k r) :
    patternWidth n (blockSize n k) k (header b) ≤ r := by
  rw [patternWidth_eq b (positive n k),Nat.size_le,Fintype.card_subtype]
  have lim := enough hk mid ok b.2
  have pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  omega

theorem completeWord_eq (P : Table.Retained a k b) :
    completeWord n a k (header b) (patternRank b ha k P).val = retainedWord b ha k P := by
  rw [completeWord,countPrefix_eq b ha,patternRank_unrank]

end GraphCounting.Wilf.Degrees.Reserve.Machine
