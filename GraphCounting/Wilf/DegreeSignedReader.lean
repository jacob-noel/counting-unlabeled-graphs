module

public import GraphCounting.Wilf.DegreeBinaryFields
public import GraphCounting.Wilf.DegreeShortWidth
public import GraphCounting.Wilf.DegreeDispatchImage
public import GraphCounting.Wilf.DegreeTableReader

/-! # The signed word reader of Lemma 11.1

Read the fixed-width fields and reconstruct the two lists. Comparing
their padded representation with the original fields forces all
unused digits to zero. The stage calculation then checks the content
of the description, including its rank and copy index.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

def flatten (n q : ℕ) (t : Label) : Raw :=
  (t.1,t.2.1,t.2.2.1,smallFields n q t.2.2.2)

def parse (n q : ℕ) (a : Raw) : Label :=
  (a.1,a.2.1,a.2.2.1,readSmall n q a.2.2.2)

/-- The reservation chooses the field width r. The stage calculation
itself reads only the mask and k, as it does before the parity test. -/
def signedAt (z : Prepared) (r : ℕ) (w : List Bool) : ℤ :=
  let n := z.1.length
  let q := Fourier.Machine.H n
  let a := readRaw n q r w
  let t := parse n q a
  if validRaw n q r w && decide (smallFields n q t.2.2.2 = a.2.2.2) then dispatch (z.1,z.2.1,0) t
  else 0

theorem signedAt_time {X : Type} {src : X ↪ List Bool}
    {Z : X → Prepared} {R : X → ℕ} {W : X → List Bool}
    (z : ComputableInPolyTime Z src encPrepared) (r : ComputableInPolyTime R src encUnary)
    (w : ComputableInPolyTime W src encBits) :
    ComputableInPolyTime (fun x => signedAt (Z x) (R x) (W x)) src encIntBin := by
  have n := length_bits.comp z.fst'
  have q := Fourier.Machine.grid_time.comp n
  have a := readRaw_time n q r w
  have parts := a.snd'.snd'.snd'
  have s := readSmall_time n q parts
  have t := a.fst'.prod (a.snd'.fst'.prod (a.snd'.snd'.fst'.prod s))
  have same := decide_eq' (smallFields_time n q s) parts
  have mask := z.fst'.prod (z.snd'.fst'.prod (const (encOut := encUnary) 0))
  exact (bool_and' (validRaw_time n q r w) same).ite (dispatch_time mask t) (const 0)

def signed (z : Prepared) (w : List Bool) : ℤ :=
  signedAt z (rankRoom z) w

def reader : TableReader := ⟨fun y => signed y.1 y.2⟩

theorem uniform : reader.Uniform :=
  signedAt_time (fst encPrepared encBits) (rankRoom_time.comp (fst encPrepared encBits))
    (snd encPrepared encBits)

variable {n q r : ℕ} {t : Label}

theorem flatten_fits (large : n+1 < q) (fit : Fits n q r t) :
    RawFits n q r (flatten n q t) :=
  ⟨fit.1,fit.2.1,fit.2.2.1,smallFields_length large fit.2.2.2,smallFields_lt large fit.2.2.2⟩

theorem parse_flatten (large : n+1 < q) (fit : Fits n q r t) :
    parse n q (flatten n q t) = t := by
  dsimp only [parse,flatten]
  rw [readSmall_eq large fit.2.2.2]

open scoped Classical

variable {bits : List Bool} {k : ℕ}

theorem large (p : SignedInput bits k) : bits.length + 1 < Fourier.Machine.H bits.length := by
  have := p.order
  have := width p
  omega

variable {d : ℕ} (p : Ready bits k d)

/-- Section 12 pads just the rank field. Its capacity follows from
the integer comparison for the reserved width. -/
theorem padded_fits (c : p.network.Copy) :
    Fits bits.length (Fourier.Machine.H bits.length) (rankRoom (bits,k,d)) (label p.input c) := by
  have h := short_fits p.input c
  have le := (rankLimit_le_iff p.input.nonzero p.mid).mpr p.field_budget.2
  exact ⟨h.1,h.2.1,h.2.2.1.trans ((rank_bounds p.input c).2.1.trans le),h.2.2.2⟩

def pack (c : p.network.Copy) : Word (reservedWidth (bits,k,d)) :=
  let v := packRaw (width p.input) (flatten_fits (large p.input) (padded_fits p c))
  fun j => v (Fin.cast p.field_budget.1.symm j)

theorem written (c : p.network.Copy) :
    List.ofFn (pack p c) =
      List.ofFn (packRaw (width p.input) (flatten_fits (large p.input) (padded_fits p c))) :=
  (List.ofFn_congr p.field_budget.1
    (packRaw (width p.input) (flatten_fits (large p.input) (padded_fits p c)))).symm

theorem read_pack (c : p.network.Copy) :
    readRaw bits.length (Fourier.Machine.H bits.length) (rankRoom (bits,k,d)) (List.ofFn (pack p c)) =
      flatten bits.length (Fourier.Machine.H bits.length) (label p.input c) := by
  rw [written,readRaw_eq]

def embedding : p.network.Copy ↪ Word (reservedWidth (bits,k,d)) where
  toFun := pack p
  inj' := by
    intro c e eq
    have same := read_pack p c
    rw [eq,read_pack] at same
    apply label_injective p.input
    rw [← parse_flatten (large p.input) (padded_fits p c),← same,parse_flatten (large p.input) (padded_fits p e)]

theorem signed_pack (c : p.network.Copy) :
    signed (bits,k,d) (List.ofFn (pack p c)) = p.network.sign c := by
  dsimp only [signed,signedAt]
  rw [read_pack,parse_flatten (large p.input) (padded_fits p c),written,validRaw_pack]
  exact (ite_eq_left (by simp [flatten])).trans (dispatch_label p.input c)

/-- A description with canonical padding has only one binary preimage. -/
theorem unique (w : Word (reservedWidth (bits,k,d))) (c : p.network.Copy)
    (ok : validRaw bits.length (Fourier.Machine.H bits.length) (rankRoom (bits,k,d))
      (List.ofFn w) = true)
    (eq : readRaw bits.length (Fourier.Machine.H bits.length) (rankRoom (bits,k,d))
      (List.ofFn w) = flatten bits.length (Fourier.Machine.H bits.length) (label p.input c)) :
    w = pack p c := by
  let u := fun i => w (Fin.cast p.field_budget.1 i)
  have same : List.ofFn w = List.ofFn u := List.ofFn_congr p.field_budget.1.symm w
  rw [same] at ok eq
  apply List.ofFn_injective
  rw [same,written,packRaw_unique (width p.input) (flatten_fits (large p.input) (padded_fits p c)) u ok eq]

theorem signed_invalid (w : Word (reservedWidth (bits,k,d))) (bad : w ∉ Set.range (embedding p)) :
    signed (bits,k,d) (List.ofFn w) = 0 := by
  dsimp only [signed,signedAt]
  split
  next guard =>
    obtain ⟨pad,fields⟩ := Bool.and_eq_true_iff.mp guard
    apply dispatch_invalid p.input
    rintro ⟨c,hit⟩
    apply bad
    refine ⟨c,(unique p w c pad ?_).symm⟩
    rw [hit]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (of_decide_eq_true fields).symm))
  next => rfl

/-- The actual prepared network supplies both the witnesses and their signs. -/
def codes : reader.Codes p where
  copy := embedding p
  read := signed_pack p
  invalid := signed_invalid p

theorem describes : reader.Describes :=
  fun p => ⟨codes p⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
