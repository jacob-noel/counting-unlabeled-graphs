module

public import GraphCounting.Wilf.DegreePatternEdge
public import GraphCounting.Wilf.DegreeTreeCodeTime
public import GraphCounting.Wilf.LocalDivisionScoreTime

/-! # The signed reader for the pattern join

Compare the incident residues at the decoded prefix. Only prefixes
having a retained extension need a weighted product. In particular,
when there are no leaves the root exists but has no signed copies.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def incident (n a k : ℕ) (h : Header) (product : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  if 0 < countPrefix n a k h u then product u else 0

/-- Arrows point from children to parent in the join. -/
def joinExcess (n a k : ℕ) (h : Header) (product : List ℕ → ℕ) (u : List ℕ) : ℤ :=
  -delta id (incident n a k h product) (4+a*a) u

def joinScore (n a k : ℕ) (h : Header) (product : List ℕ → ℕ) (p : ℕ × ℕ) (i : ℕ) : ℤ :=
  let decoded := treeRead n a k h p
  let z := joinExcess n a k h product decoded.2
  if decoded.1 then
    if i < z.natAbs / n.factorial then z.sign else 0
  else 0

section Time

variable {X : Type} {src : X ↪ List Bool} {n a k i : X → ℕ}
    {h : X → Header} {p : X → ℕ × ℕ} {product : X → List ℕ → ℕ}
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (he : ComputableInPolyTime (fun y : X × List ℕ => product y.1 y.2)
      (encProd src (encList encUnary)) encNat)

include hn ha hk hh he

theorem joinExcess_time {u : X → List ℕ} (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime
      (fun x => joinExcess (n x) (a x) (k x) (h x) (product x) (u x)) src encIntBin := by
  have x := fst src (encList encUnary)
  have q := countPrefix_time (hn.comp x) (ha.comp x) (hk.comp x) (hh.comp x) (snd _ _)
  apply intBin_neg.comp
  exact delta_poly (project := fun _ : X => @id ℕ)
    (f := fun x => incident (n x) (a x) (k x) (h x) (product x)) (snd src encNat) id'
    (ite_decide (binary_lt' (const 0) q) he (const 0)) (unary_add' (const 4) (unary_mul' ha ha)) hu

theorem joinScore_time (hp : ComputableInPolyTime p src encPrefixCode)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime
      (fun x => joinScore (n x) (a x) (k x) (h x) (product x) (p x) (i x)) src encIntBin := by
  have read := treeRead_time hn ha hk hh hp
  have z := joinExcess_time hn ha hk hh he read.snd'
  have count := binary_div' (intBin_natAbs.comp z) (binary_factorial.comp hn)
  exact read.fst'.ite (ite_decide (binary_lt' (unary_to_binary.comp hi) count)
    (intBin_sign.comp z) (const 0)) (const 0)

end Time

noncomputable section

open Fourier Finset
open scoped Classical

private def joinAlphabet (a : ℕ) : Letter a ≃ Fin (4+a*a) :=
  Equiv.ofBijective (fun y => ⟨letterCode y,letterCode_lt y⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ e => letterCode_injective (congrArg Fin.val e),?_⟩
    rw [Fintype.card_sum,Fintype.card_option,Fintype.card_option,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega)

variable {n a h : ℕ} [Fact h.Prime] (ha : 0 < a) (k : ℕ) (S : Finset ℕ)
    (hn : n < h) (b : Table.Sides n) (x : Table.GridAt h b)
    (product : List ℕ → ℕ)

/-- Specification for the cost product on a nonempty interval.
The machine receives only the digits up to the cut. -/
def ReadsProduct : Prop :=
  ∀ (P : Table.Retained a k b) (d : ℕ), d ≤ 2*n.choose 2+1 →
    product ((retainedWord b ha k P).take d) =
      (project n.factorial h (Table.patternEdge k S hn b x (wordCut ha P.val d))).val

variable (reads : ReadsProduct ha k S hn b x product)

include reads in
theorem incident_eq (u : List (Letter a)) :
    incident n a k (header b) product (u.map letterCode) =
      (project n.factorial h ((Table.patternTree n ha k h).value
        (Table.split a k S hn) ⟨b,x⟩ u)).val := by
  simp only [incident,countPrefix_eq b ha,prefixCountAt,languageCount_pos,List.length_map,retainedWord,← List.map_take,
    (List.map_injective_iff.mpr letterCode_injective).eq_iff]
  split
  next someWord =>
    obtain ⟨P,eq⟩ := someWord
    have len : u.length ≤ 2*n.choose 2+1 := by
      have e := congrArg List.length eq
      rw [List.length_take,patternWord_length] at e
      exact e.symm.trans_le (min_le_right _ _)
    have val := reads P u.length len
    rw [retainedWord,← List.map_take,eq,← Table.patternTree_cut ha k S hn b x P.val _ len,eq] at val
    exact val
  next empty =>
    have zero : (Table.patternTree n ha k h).value (Table.split a k S hn) ⟨b,x⟩ u = 0 := by
      apply sum_eq_zero
      rintro ⟨c,P,y⟩ hj
      simp only [mem_filter] at hj
      have pair := Prod.mk.inj hj.2
      have root : (⟨c,y⟩ : Table.EmptyAt n h) = ⟨b,x⟩ := pair.1
      cases root
      exact (empty ⟨P,pair.2⟩).elim
    simp [zero]

include reads in
theorem joinExcess_eq (u : List (Letter a)) :
    joinExcess n a k (header b) product (u.map letterCode) =
      -(Table.patternTree n ha k h).difference (Table.split a k S hn)
        (fun t => (project n.factorial h t).val) (⟨b,x⟩,u) := by
  apply congrArg Neg.neg
  exact delta_eq (project := id) (joinAlphabet a) u (incident n a k (header b) product) (fun v =>
    ((project n.factorial h ((Table.patternTree n ha k h).value
      (Table.split a k S hn) ⟨b,x⟩ v)).val : ℤ)) fun v _ =>
        congrArg (fun r : ℕ => (r : ℤ)) (incident_eq ha k S hn b x product reads v)

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
