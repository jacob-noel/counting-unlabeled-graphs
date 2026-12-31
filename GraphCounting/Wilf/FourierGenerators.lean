module

public import GraphCounting.Wilf.FourierMachine

/-! # Generators, normalization and geometric sums -/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Turing.MultiTapeTM ComputableInPolyTime LocalDivision

abbrev z (m : ℕ) : Value m := Truncated.z _ _
abbrev g (m : ℕ) := points (large m)
abbrev enc (m : ℕ) := codec.encode m

def minus (m : ℕ) := codec.nat m ((N m).factorial-1)
def normal (m : ℕ) := codec.nat m (BinaryGcd.modInv (H m) (N m).factorial)
def variableZ (m : ℕ) := (truncation baseCodec degree_time).generator m 1
def point (m j : ℕ) :=
  (truncation baseCodec degree_time).constant m
    ((cyclotomic factorial_time grid_time).generator m j)

theorem minus_eq (m : ℕ) : minus m = enc m (-1) := by
  rw [minus, codec.nat_eq, Nat.cast_sub (Nat.factorial_pos _), factorial_zero,
    Nat.cast_one, zero_sub]

theorem normal_eq (m : ℕ) : normal m = enc m (g m).normal := by
  have eq := BinaryGcd.natCast_modInv_eq_inv (Nat.factorial_pos (N m))
    ((grid_prime m).out.coprime_factorial_of_lt (large m))
  let f : ZMod (N m).factorial →+* Value m :=
    (AdjoinRoot.of _).comp (AdjoinRoot.of _)
  rw [normal, codec.nat_eq, ← map_natCast f, eq]
  rfl

theorem variableZ_eq (m : ℕ) : variableZ m = enc m (z m) := by
  rw [variableZ, Codec.Relation.generator_eq, pow_one]
  rfl

theorem point_eq (m j : ℕ) : point m j = enc m ((g m).point (j : ZMod (H m))) := by
  rw [point, Codec.Relation.generator_eq]
  change (truncation baseCodec degree_time).constant m
      (baseCodec.encode m (root _ _ ^ j)) =
    enc m (AdjoinRoot.of _ (root _ _ ^ (j : ZMod (H m)).val))
  rw [ZMod.val_natCast, periodic]
  exact (truncation baseCodec degree_time).constant_eq m _

theorem point_neg (m j : ℕ) :
    point m (H m-j%H m) = enc m ((g m).point (-(j : ZMod (H m)))) := by
  rw [point_eq, Nat.cast_sub (Nat.mod_lt _ (grid_prime m).out.pos).le, ZMod.natCast_self,
    ZMod.natCast_mod, zero_sub]

def geometric (m : ℕ) (b : Word) :=
  codec.total m (D m+1) (codec.pow m b)

theorem geometric_eq (m : ℕ) {b : Value m} (nil : b^(D m+1) = 0) :
    geometric m (enc m b) = enc m (_root_.Ring.inverse (1-b)) := by
  rw [inverse_sum nil]
  exact codec.total_eq m _ _ _ (fun i _ => codec.pow_eq m b i)

theorem minus_time : ComputableInPolyTime minus encUnary encWord :=
  codec.nat_poly id' (binary_sub' factorial_time (const 1))

theorem normal_time : ComputableInPolyTime normal encUnary encWord :=
  codec.nat_poly id' (binary_modInv' (unary_to_binary.comp grid_time) factorial_time)

theorem variableZ_time : ComputableInPolyTime variableZ encUnary encWord :=
  (truncation baseCodec degree_time).generator_poly.comp (id'.prod (const 1))

variable {Y : Type} {src : Y ↪ List Bool} {m j : Y → ℕ} {b : Y → Word}

theorem point_time (hm : ComputableInPolyTime m src encUnary)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun y => point (m y) (j y)) src encWord :=
  (truncation baseCodec degree_time).constant_poly.comp
    (hm.prod ((cyclotomic factorial_time grid_time).generator_poly.comp (hm.prod hj)))

theorem point_neg_time (hm : ComputableInPolyTime m src encUnary)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun y => point (m y) (H (m y)-j y%H (m y))) src encWord :=
  point_time hm (unary_sub' (grid_time.comp hm) (unary_mod' hj (grid_time.comp hm)))

theorem geometric_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime b src encWord) :
    ComputableInPolyTime (fun y => geometric (m y) (b y)) src encWord :=
  codec.total_poly hm (unary_add' (degree_time.comp hm) (const 1))
    (codec.pow_poly (hm.comp (fst _ _)) (hb.comp (fst _ _)) (snd _ _))

end GraphCounting.Wilf.Fourier.Machine
