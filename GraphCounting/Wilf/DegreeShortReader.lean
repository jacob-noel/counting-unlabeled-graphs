module

public import GraphCounting.Wilf.DegreeSignedReader

/-! # Short signed copies (Lemma 11.1)

The input length determines the candidate width of the rank field.
Recompute its exact width from the decoded header and stage. Checking
the length rules out a second description obtained by adding zeros.
The remaining checks and the sign computation are the ones used in
the padded verifier.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

def fixedBits (z : Prepared) := Table.overhead z.1.length (Fourier.Machine.H z.1.length)

def shortLabel (z : Prepared) (w : List Bool) : Label :=
  let n := z.1.length
  let q := Fourier.Machine.H n
  parse n q (readRaw n q (w.length - fixedBits z) w)

def short (z : Prepared) (w : List Bool) : ℤ :=
  if w.length = fixedBits z + rankBits z (shortLabel z w) then
    signedAt z (w.length - fixedBits z) w
  else 0

theorem short_time :
    ComputableInPolyTime (fun y : Prepared × List Bool => short y.1 y.2)
      (encProd encPrepared encBits) encIntBin := by
  have z := fst encPrepared encBits
  have w := snd encPrepared encBits
  have n := length_bits.comp z.fst'
  have q := Fourier.Machine.grid_time.comp n
  have digits := binary_size.comp (unary_to_binary.comp q)
  have overhead := unary_add' (const 3)
    (unary_mul' digits (unary_add' (unary_mul' (const 4) n) (const 5)))
  have len := length_bits.comp w
  have r := unary_sub' len overhead
  have a := readRaw_time n q r w
  have lists := readSmall_time n q a.snd'.snd'.snd'
  have t := a.fst'.prod (a.snd'.fst'.prod (a.snd'.snd'.fst'.prod lists))
  have check := decide_eq' len (unary_add' overhead (rankBits_time z t))
  exact ite_decide check (signedAt_time z r w) (const 0)

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

def shortWord (c : p.network.Copy) : List Bool :=
  List.ofFn (packRaw (width p) (flatten_fits (large p) (short_fits p c)))

theorem short_length (c : p.network.Copy) :
    (shortWord p c).length = fixedBits (bits,k,0) + rankBits (bits,k,0) (label p c) :=
  List.length_ofFn

theorem short_bound (c : p.network.Copy) :
    ((shortWord p c).length : ℝ) ≤ theta * reference bits.length k +
      (30*bits.length*(bits.length.size+1) + 12*bits.length + 1 : ℕ) := by
  have h := Table.overhead_bound (by have := p.order; omega : 0 < bits.length) p.grid.2
  have le : (fixedBits (bits,k,0) : ℝ) ≤ 30*bits.length*((bits.length.size : ℝ)+1) := by
    unfold fixedBits
    exact_mod_cast h
  rw [short_length]
  push_cast
  linarith only [le,(rank_bounds p c).2.2]

theorem short_label (c : p.network.Copy) :
    shortLabel (bits,k,0) (shortWord p c) = label p c := by
  dsimp only [shortLabel]
  rw [short_length,Nat.add_sub_cancel_left,shortWord,readRaw_eq]
  exact parse_flatten (large p) (short_fits p c)

def shortEmbedding : p.network.Copy ↪ List Bool where
  toFun := shortWord p
  inj' := by
    intro c e eq
    apply label_injective p
    rw [← short_label p c,eq,short_label]

theorem short_sign (c : p.network.Copy) :
    short (bits,k,0) (shortWord p c) = p.network.sign c := by
  rw [short,short_label,short_length,ite_eq_left rfl,Nat.add_sub_cancel_left]
  dsimp only [signedAt,shortWord]
  rw [readRaw_eq,parse_flatten (large p) (short_fits p c),validRaw_pack]
  exact (ite_eq_left (by simp [flatten])).trans (dispatch_label p c)

include p in
private theorem candidate (w : List Bool) (h : short (bits,k,0) w ≠ 0) :
    ∃ c : p.network.Copy,
      w.length = fixedBits (bits,k,0) + rankBits (bits,k,0) (label p c) ∧
      validRaw bits.length (Fourier.Machine.H bits.length) (w.length - fixedBits (bits,k,0)) w = true ∧
      readRaw bits.length (Fourier.Machine.H bits.length) (w.length - fixedBits (bits,k,0)) w =
        flatten bits.length (Fourier.Machine.H bits.length) (label p c) := by
  rw [short] at h
  split at h
  next len =>
    dsimp only [signedAt] at h
    split at h
    next valid =>
      obtain ⟨pad,fields⟩ := Bool.and_eq_true_iff.mp valid
      have mem : shortLabel (bits,k,0) w ∈ Set.range (label p) := by
        by_contra bad
        exact h (dispatch_invalid p _ bad)
      obtain ⟨c,eq⟩ := mem
      refine ⟨c,?_,pad,?_⟩
      · rwa [eq]
      · rw [eq]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (of_decide_eq_true fields).symm))
    next => contradiction
  next => contradiction

theorem short_valid (w : List Bool) :
    short (bits,k,0) w ≠ 0 ↔ w ∈ Set.range (shortEmbedding p) := by
  constructor
  · intro h
    obtain ⟨c,len,guard,fields⟩ := candidate p w h
    rw [len,Nat.add_sub_cancel_left] at guard fields
    let v : Word (fixedBits (bits,k,0) + rankBits (bits,k,0) (label p c)) :=
      fun i => w.get (Fin.cast len.symm i)
    have written : List.ofFn v = w := by
      rw [← List.ofFn_congr len w.get,List.ofFn_get]
    rw [← written] at guard fields
    have exactWord := packRaw_unique (width p) (flatten_fits (large p) (short_fits p c))
      v guard fields
    exact ⟨c,(congrArg List.ofFn exactWord).symm.trans written⟩
  · rintro ⟨c,rfl⟩
    change short (bits,k,0) (shortWord p c) ≠ 0
    rw [short_sign,Network.sign]
    intro zero
    have eq := Int.sign_mul_natAbs (p.network.carry c.1)
    rw [zero,zero_mul] at eq
    have lt := Nat.zero_lt_of_lt c.2.isLt
    rw [← eq] at lt
    exact Nat.not_lt_zero _ lt

/-- The choice of a final degree in §12.1 is irrelevant to these
computations. Use the same dummy field for every input. -/
def fromMask (bits : List Bool) : Prepared :=
  (bits,Insertion.Upper.radius bits.length (allowedSet bits),0)

def shortMask (x : List Bool × List Bool) := short (fromMask x.1) x.2

theorem shortMask_time : ComputableInPolyTime shortMask (encProd encBits encBits) encIntBin := by
  have z : ComputableInPolyTime fromMask encBits encPrepared :=
    id'.prod (radius_time.prod (const 0))
  exact short_time.comp ((z.comp (fst encBits encBits)).prod (snd encBits encBits))

/-- Lemma 11.1 for every mask of positive radius. The same procedure
recognizes the exact image and returns the sign, before the parity test
or any reservation of floor positions. -/
theorem short_code :
    ComputableInPolyTime shortMask (encProd encBits encBits) encIntBin ∧
    ∀ bits : List Bool, ∀ hk : 0 < Insertion.Upper.radius bits.length (allowedSet bits),
      let p := SignedInput.of_mask bits hk
      let n := bits.length
      let k := Insertion.Upper.radius n (allowedSet bits)
      ∃ code : p.network.Copy ↪ List Bool,
        (∀ c, ((code c).length : ℝ) ≤ theta * reference n k +
          (30*n*(n.size+1) + 12*n + 1 : ℕ)) ∧
        (∀ w, shortMask (bits,w) ≠ 0 ↔ w ∈ Set.range code) ∧
        (∀ c, shortMask (bits,code c) = p.network.sign c) := by
  refine ⟨shortMask_time,fun bits hk => ?_⟩
  let p := SignedInput.of_mask bits hk
  exact ⟨shortEmbedding p,short_bound p,short_valid p,short_sign p⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
