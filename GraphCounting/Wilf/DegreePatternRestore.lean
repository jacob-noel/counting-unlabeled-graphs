module

public import GraphCounting.Wilf.DegreeTreeCodeTime
public import GraphCounting.Wilf.DegreeCellLookup
public import GraphCounting.Wilf.DegreeOutsideLookup

/-! # From the pattern rank to the input matrix

Restore every bit in the standard realization. Each pair belongs to
exactly one strip cell or one outside orbit. The rank is checked
against the number of retained patterns before accepting a matrix.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

def recoverPattern (n a : ℕ) (h : Header) (u : List ℕ) : Board :=
  make n fun i j => decide (i ≠ j) &&
    (recoverCell n a h u i j || recoverOutside n a h u i j)

def readPattern (n a k : ℕ) (h : Header) (r : ℕ) : Bool × Board :=
  (decide (r < countPrefix n a k h []), recoverPattern n a h (completeWord n a k h r))

def writePattern (n a k : ℕ) (h : Header) (G : Board) : ℕ :=
  (treeCode n a k h (patternStream n a h G)).2

section Correctness

open scoped Classical
variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (k : ℕ)

theorem recoverPattern_eq (P : Pattern b.2 a) :
    recoverPattern n a (header b) (numericWord b ha P) =
      matrixOf (⟨P,fun _ _ => ⟨0,ha⟩⟩ : Record b.2 a) := by
  let R : Record b.2 a := ⟨P,fun _ _ => ⟨0,ha⟩⟩
  apply make_eq
  intro i j
  by_cases ne : i = j
  · subst j
    simp
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,and_iff_right (Fin.val_ne_of_ne ne),
    Bool.or_eq_true,recoverCell_iff b ha P ne,recoverOutside_iff b ha P ne,decide_eq_true_eq]
  let o := pairClass (Table.rep b.1) i j ne
  change _ ↔ orbitBits (realize b.2 a R) o
  rw [orbit_bits]
  constructor
  · rintro (⟨c,eq,one⟩|⟨t,eq,one⟩)
    · exact (congrArg (edgeBits R) eq).mp one
    · exact (congrArg (edgeBits R) eq).mp ((bits_outside R t).mpr one)
  · intro one
    by_cases mem : o ∈ Set.range (cellOrbit (side := b.2) (a := a))
    · obtain ⟨c,eq⟩ := mem
      exact Or.inl ⟨c,eq,(congrArg (edgeBits R) eq).mpr one⟩
    · exact Or.inr ⟨⟨o,mem⟩,rfl,(bits_outside R ⟨o,mem⟩).mp one⟩

theorem writePattern_eq (P : Table.Retained a k b) :
    writePattern n a k (header b) (board (startGraph ha ⟨b,P⟩)) =
      (patternRank b ha k P).val := by
  let R : Record b.2 a := ⟨P.val,fun _ _ => ⟨0,ha⟩⟩
  change (treeCode n a k (header b) (patternStream n a (header b) (matrixOf R))).2 = _
  rw [patternStream_eq b ha R,treeCode,countPrefix_eq b ha]
  rfl

theorem readPattern_rank (P : Table.Retained a k b) :
    readPattern n a k (header b) (patternRank b ha k P).val =
      (true,board (startGraph ha ⟨b,P⟩)) := by
  rw [readPattern,countPrefix_eq b ha,prefixCountAt_empty,completeWord_eq b ha P]
  exact Prod.ext (decide_eq_true (Fin.isLt _)) (recoverPattern_eq b ha P.val)

theorem readPattern_iff (r : ℕ) (G : Board) :
    readPattern n a k (header b) r = (true,G) ↔
      ∃ P : Table.Retained a k b, board (startGraph ha ⟨b,P⟩) = G ∧
        writePattern n a k (header b) G = r := by
  constructor
  · intro eq
    have lt := (Prod.mk.inj eq).1
    change decide (r < countPrefix n a k (header b) []) = true at lt
    rw [countPrefix_eq b ha,prefixCountAt_empty,decide_eq_true_eq] at lt
    obtain ⟨P,er⟩ := (patternRank b ha k).surjective ⟨r,lt⟩
    have rankEq : (patternRank b ha k P).val = r := congrArg Fin.val er
    rw [← rankEq,readPattern_rank] at eq
    have graph := (Prod.mk.inj eq).2
    exact ⟨P,graph,by rw [← graph,writePattern_eq,rankEq]⟩
  · rintro ⟨P,rfl,rfl⟩
    rw [writePattern_eq,readPattern_rank]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n a k r : X → ℕ}
    {h : X → Header} {G : X → Board} {u : X → List ℕ}

theorem recoverPattern_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => recoverPattern (n x) (a x) (h x) (u x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  have x := p.fst'
  exact bool_and' (decide_ne i j) (bool_or'
    (recoverCell_time (hn.comp x) (ha.comp x) (hh.comp x) (hu.comp x) i j)
    (recoverOutside_time (hn.comp x) (ha.comp x) (hh.comp x) (hu.comp x) i j))

theorem writePattern_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => writePattern (n x) (a x) (k x) (h x) (G x)) src encNat :=
  (treeCode_time hn ha hk hh (patternStream_time hn ha hh hG)).snd'

theorem readPattern_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => readPattern (n x) (a x) (k x) (h x) (r x))
      src (encProd encBool encBoard) :=
  (binary_lt' hr (countPrefix_time hn ha hk hh (const []))).prod
    (recoverPattern_time hn ha hh (completeWord_time hn ha hk hh hr))

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
