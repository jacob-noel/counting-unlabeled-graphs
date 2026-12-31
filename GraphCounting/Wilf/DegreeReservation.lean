module

public import GraphCounting.Wilf.DegreeReserveView
public import GraphCounting.Wilf.DegreeReserveWordTime

/-! # The binary reservation on the prepared network

We run the floor algorithms at the dimensions computed from the mask.
The word length used to test the binomial rank is also the number
of bits available to name a signed copy.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Layout LocalDivision Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

def writeWord (x : Prepared) (r : ℕ) : View :=
  present x.1.length (blockSize x.1.length x.2.1) x.2.2 (packWord x r)

def readWord (x : Prepared) (v : View) : Bool × ℕ :=
  if rightHeader x.1.length x.2.2 v.1 then unpackWord x v.2.1 v.2.2 else (false,0)

variable {X : Type} {src : X ↪ List Bool} {x : X → Prepared} {r : X → ℕ} {v : X → View}

theorem writeWord_time (hx : ComputableInPolyTime x src encPrepared)
    (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun i => writeWord (x i) (r i)) src encView := by
  have n := length_bits.comp hx.fst'
  exact present_time n (blockSize_poly n hx.snd'.fst') hx.snd'.snd' (packWord_time hx hr)

theorem readWord_time (hx : ComputableInPolyTime x src encPrepared)
    (hv : ComputableInPolyTime v src encView) :
    ComputableInPolyTime (fun i => readWord (x i) (v i)) src (encProd encBool encNat) :=
  (rightHeader_time (length_bits.comp hx.fst') hx.snd'.snd' hv.fst').ite
    (unpackWord_time hx hv.snd'.fst' hv.snd'.snd') (const (false,0))

noncomputable section

variable {bits : List Bool} {n k d m : ℕ}
  (p : let a := blockSize n k
       let s := rows n a k
       Params n s (n-1-s) a k d)
  (len : bits.length = n) (hk : k ∈ allowedSet bits) (hd : d ∈ allowedSet bits)
  (bound : ∀ r ∈ allowedSet bits, min r (n-1-r) ≤ k)
  (capacity : let a := blockSize n k
              let s := rows n a k
              n.factorial * n^(n-1-s) ≤ a.factorial ^ (s/a * (k/2)))
  (size : let s := rows n (blockSize n k) k
          ∑ i, beta n s (n-1-s) k d i = 2*m)

theorem positive (n k : ℕ) : 0 < blockSize n k :=
  lt_of_lt_of_le (by decide : 0 < 2) block_lower

include len

theorem writeWord_eq (w : Word (Lower.width (n-1-rows n (blockSize n k) k) m)) :
    writeWord (bits,k,d) (equivFin _ w).val =
      view (positive n k) (reserveBits p hk hd bound capacity size w) := by
  simp only [writeWord,len,packWord_eq p len size w]
  exact writeFloor_eq p len hk hd bound capacity size
    (middleGraphs (p.middle_data size).edge_limit w) _

theorem readWord_eq (z : Upper.Floor n (blockSize n k) k (allowedSet bits)) :
    readWord (bits,k,d) (view (positive n k) z) =
      match readBits p hk hd bound capacity size z with
      | none => (false,0)
      | some w => (true,(equivFin _ w).val) := by
  have h := extract_eq p hk hd bound capacity size z
  rw [← readFloor_eq p len hk hd bound capacity size z (positive n k)] at h
  refine Eq.trans ?_ (h.trans ?_)
  simp only [readWord,len,unpackWord_eq len size,readFloor]
  · split <;> rfl
  · cases readBits p hk hd bound capacity size z <;> rfl

theorem readWord_image (z : Upper.Floor n (blockSize n k) k (allowedSet bits)) :
    (readWord (bits,k,d) (view (positive n k) z)).1 = true ↔
      z ∈ Set.range (reserveBits p hk hd bound capacity size) := by
  rw [readWord_eq p len hk hd bound capacity size z,Set.mem_range]
  simp only [← readBits_eq]
  cases readBits p hk hd bound capacity size z <;> simp

theorem readWord_reserve (w : Word (Lower.width (n-1-rows n (blockSize n k) k) m)) :
    readWord (bits,k,d) (view (positive n k) (reserveBits p hk hd bound capacity size w)) =
      (true,(equivFin _ w).val) := by
  rw [readWord_eq p len hk hd bound capacity size,readBits_reserve]

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
