module

public import GraphCounting.Wilf.DegreePositionWrite
public import GraphCounting.Wilf.DegreeWeight

/-! # Using the reservation in the signed verifier

The input weight determines which positions exist. The reservation
then determines which of them carry a signed word. Only the signed
word evaluator and its coding proof remain as parameters.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees

open LocalDivision Reserve.Machine Turing.MultiTapeTM ComputableInPolyTime

structure TableReader where
  signed : Prepared × List Bool → ℤ

namespace TableReader

variable (D : TableReader)

def reader : Reader Prepared where
  width x := positionWidth x.1.length
  valid y := positionValid inputWeight y.1 y.2
  reserved y := (readPosition y).1
  inverse y := (readPosition y).2
  signed := D.signed

def Uniform : Prop :=
  ComputableInPolyTime D.signed (encProd encPrepared encBits) encIntBin

theorem uniform (h : D.Uniform) : D.reader.Uniform encPrepared := by
  have width := positionWidth_time.comp (length_bits.comp (fst encBits (encProd encUnary encUnary)))
  exact ⟨width,positionValid_time inputWeight_time,readPosition_time.fst',
    readPosition_time.snd',h⟩

variable {bits : List Bool} {k d : ℕ} (p : Ready bits k d)

/-- The fields still required of the table computation. -/
structure Codes where
  copy : p.network.Copy ↪ Word (reservedWidth (bits,k,d))
  read : ∀ c, D.signed ((bits,k,d), List.ofFn (copy c)) = p.network.sign c
  invalid : ∀ w : Word (reservedWidth (bits,k,d)), w ∉ Set.range copy →
    D.signed ((bits,k,d), List.ofFn w) = 0

def Describes : Prop :=
  ∀ {A k d} (q : Ready A k d), Nonempty (D.Codes q)

theorem describes (h : D.Describes) : DescribesTable D.reader := by
  intro A k d q
  obtain ⟨codes⟩ := h q
  obtain ⟨e,_,image,recover⟩ := reservation_codes q
  exact ⟨⟨reservedWidth (A,k,d),positionCode q,codes.copy,e,
    positionValid_iff q (inputWeight_spec A k d),image,fun w => congrArg Prod.snd (recover w),
    codes.read,codes.invalid⟩⟩

end TableReader

end GraphCounting.Wilf.Degrees
