module

public import GraphCounting.Wilf.FourierGenerators

/-! # The arithmetic performed at a row or column

The factors of (9.4) use a mark v per cycle. The ordinary calculation
sets v = z^r. The degree restrictions of §11.3 also include a grid
point and a cost weight. Both evaluations use the same nilpotence bound.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Turing.MultiTapeTM ComputableInPolyTime LocalDivision.Unrestricted

def index (m : ℕ) : ZMod (H m) ≃ Fin (H m) := (ZMod.finEquiv _).toEquiv.symm

theorem index_cast (m : ℕ) (t : ZMod (H m)) : (Code.grid (index m) t : ZMod (H m)) = t := by
  have fin (h : ℕ) [NeZero h] (a : ZMod h) :
      Code.grid (ZMod.finEquiv h).toEquiv.symm a = a.val := by
    cases h with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ h => rfl
  rw [index, fin, ZMod.natCast_zmod_val]

def column (m i t j : ℕ) :=
  codec.mul m (codec.pow m (point m (H m-t%H m)) i)
    (if j = 0 then codec.nat m 1 else codec.add m (codec.pow m (point m t) j)
      (codec.pow m (point m (H m-t%H m)) j))

def markedCorrection (m : ℕ) (v : Word) :=
  geometric m (codec.mul m (minus m) (codec.pow m v 2))

def markedFactor (m r : ℕ) (v : Word) (t : ℕ) :=
  let p := codec.pow m (point m t) r
  let q := codec.pow m (point m (H m-t%H m)) r
  let a := codec.mul m (codec.pow m v 2) p
  codec.mul m (codec.mul m (codec.add m (codec.nat m 1) (codec.mul m (minus m) a))
    (geometric m (codec.mul m v p))) (geometric m (codec.mul m v q))

def correction (m r : ℕ) := markedCorrection m (codec.pow m (variableZ m) r)

def factor (m r t : ℕ) := markedFactor m r (codec.pow m (variableZ m) r) t

def data (m : ℕ) : Data Word :=
  ⟨minus m, normal m, column m, correction m, factor m⟩

/-- The symmetric column calculation also applies to raw grid indices. -/
theorem column_cast {n : ℕ} (m : ℕ) (i j : Fin (n+1)) (t : ℕ) :
    column m i.val t j.val = enc m (kernel (g m) i (t : ZMod (H m)) j) := by
  simp only [column, point_neg]
  simp only [point_eq, kernel, basis]
  split
  · simp only [enc,codec.pow_eq,codec.nat_eq,Nat.cast_one,codec.mul_eq,
      map_one,Grid.power,neg_mul,mul_neg]
  · simp only [enc,codec.pow_eq,codec.add_eq,codec.mul_eq,map_add,Grid.evaluate_T,
      Int.cast_neg,Int.cast_natCast,Grid.power,neg_mul,mul_neg]

theorem column_eq (m : ℕ) (i : Fin (N m+1)) (t : ZMod (H m)) (j : Fin (N m+1)) :
    column m i.val (Code.grid (index m) t) j.val = enc m (kernel (g m) i t j) := by
  rw [column_cast m i j,index_cast]

theorem nil_power (m : ℕ) {r : ℕ} (hr : 0 < r) :
    (z m ^ r)^(D m+1) = 0 := by
  rw [← pow_mul, Nat.mul_comm r, pow_mul, show z m ^ (D m+1) = 0 from Truncated.z_nil, zero_pow hr.ne']

theorem markedCorrection_eq (m : ℕ) {v : Value m} (nil : v^(D m+1) = 0) :
    markedCorrection m (enc m v) = enc m (_root_.Ring.inverse (1+v^2)) := by
  have square : (-(v^2))^(D m+1) = 0 := by
    rw [neg_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, nil, zero_pow (by decide), mul_zero]
  simp only [markedCorrection, minus_eq, enc, codec.pow_eq, codec.mul_eq, neg_one_mul]
  simpa only [sub_neg_eq_add] using geometric_eq m square

theorem markedFactor_cast (m r : ℕ) {v : Value m} (nil : v^(D m+1) = 0) (t : ℕ) :
    markedFactor m r (enc m v) t = enc m (rowFactor (g m) r v (t : ZMod (H m))) := by
  have scaled (u : Value m) : (v * u)^(D m+1) = 0 := by rw [mul_pow, nil, zero_mul]
  simp only [markedFactor, point_neg]
  simp only [point_eq, minus_eq, enc, codec.nat_eq, Nat.cast_one, codec.pow_eq,
    codec.mul_eq, codec.add_eq, neg_one_mul, rowFactor, sub_eq_add_neg]
  rw [geometric_eq m (scaled _), geometric_eq m (scaled _), codec.mul_eq, codec.mul_eq]
  simp only [sub_eq_add_neg]

theorem markedFactor_eq (m r : ℕ) {v : Value m} (nil : v^(D m+1) = 0) (t : ZMod (H m)) :
    markedFactor m r (enc m v) (Code.grid (index m) t) = enc m (rowFactor (g m) r v t) := by
  rw [markedFactor_cast m r nil, index_cast]

theorem correction_eq (m : ℕ) {r : ℕ} (hr : 0 < r) :
    correction m r = enc m (_root_.Ring.inverse (1+(z m ^ r)^2)) := by
  rw [correction, variableZ_eq, codec.pow_eq]
  exact markedCorrection_eq m (nil_power m hr)

theorem factor_eq (m : ℕ) {r : ℕ} (hr : 0 < r) (t : ZMod (H m)) :
    factor m r (Code.grid (index m) t) = enc m (rowFactor (g m) r (z m ^ r) t) := by
  rw [factor, variableZ_eq, codec.pow_eq]
  exact markedFactor_eq m r (nil_power m hr) t

theorem realizes (m : ℕ) :
    Data.Realizes codec m (data m) (factorsAt (large m)) (index m) :=
  ⟨minus_eq m, normal_eq m, column_eq m, fun _ hr _ => correction_eq m hr,
    fun _ hr _ => factor_eq m hr⟩

section Time

variable {X : Type} {src : X ↪ List Bool} {m r t : X → ℕ} {v : X → Word}

theorem markedCorrection_time (hm : ComputableInPolyTime m src encUnary)
    (hv : ComputableInPolyTime v src encWord) :
    ComputableInPolyTime (fun x => markedCorrection (m x) (v x)) src encWord :=
  geometric_time hm (codec.mul_poly hm (minus_time.comp hm) (codec.pow_poly hm hv (const 2)))

theorem markedFactor_time (hm : ComputableInPolyTime m src encUnary)
    (hr : ComputableInPolyTime r src encUnary) (hv : ComputableInPolyTime v src encWord)
    (ht : ComputableInPolyTime t src encUnary) :
    ComputableInPolyTime (fun x => markedFactor (m x) (r x) (v x) (t x)) src encWord := by
  have p := codec.pow_poly hm (point_time hm ht) hr
  have q := codec.pow_poly hm (point_neg_time hm ht) hr
  have a := codec.mul_poly hm (codec.pow_poly hm hv (const 2)) p
  have top := codec.add_poly hm (codec.nat_poly hm (const 1))
    (codec.mul_poly hm (minus_time.comp hm) a)
  exact codec.mul_poly hm (codec.mul_poly hm top (geometric_time hm (codec.mul_poly hm hv p)))
    (geometric_time hm (codec.mul_poly hm hv q))

end Time

theorem efficient : Data.Efficient encUnary encWord data where
  minus := minus_time
  normal := normal_time
  kernel := by
    let P := encProd (encProd encUnary encUnary) encUnary
    have u := fst P encUnary
    have m := u.fst'.fst'
    have i := u.fst'.snd'
    have t := u.snd'
    have j := snd P encUnary
    have neg := point_neg_time m t
    exact codec.mul_poly m (codec.pow_poly m neg i)
      (ite_decide (unary_beq j (const 0)) (codec.nat_poly m (const 1))
        (codec.add_poly m (codec.pow_poly m (point_time m t) j) (codec.pow_poly m neg j)))
  outside := by
    have m := fst encUnary encUnary
    have v := codec.pow_poly m (variableZ_time.comp m) (snd _ _)
    exact markedCorrection_time m v
  symbol := by
    have mr := fst (encProd encUnary encUnary) encUnary
    have m := mr.fst'
    have r := mr.snd'
    have t := snd (encProd encUnary encUnary) encUnary
    have v := codec.pow_poly m (variableZ_time.comp m) r
    exact markedFactor_time m r v t

end GraphCounting.Wilf.Fourier.Machine
