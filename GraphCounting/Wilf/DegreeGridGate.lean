module

public import GraphCounting.Wilf.DegreePatternReader
public import GraphCounting.Wilf.DegreeWeightedStrips
public import GraphCounting.Wilf.DegreeGridPrefix

/-! # Cycle tests during the grid split

At the first visit to a cycle the Fourier summand replaces the
indicator. Further visits to that same cycle refer to the same
summand. The strip recurrence reads these tests at the possible
degrees of its rows.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Cost Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def gridGate (m : ℕ) (bits : List Bool) (h : Header) (u : List ℕ) (i d : ℕ) :=
  let s := h.2.getD i false
  let x := gridArrow bits.length h u i
  if x.1 then
    baseCodec.mul m (baseCodec.mul m (scalarNormal m) (gridTest m bits s x.2))
      (baseCodec.pow m (scalarPoint m x.2) d)
  else baseCodec.nat m (if bits.getD d false && decide (high bits.length d = s) then 1 else 0)

theorem gridGate_eq {n : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)
    (b : Table.Sides n) (x : Table.GridAt (Fourier.Machine.H m) b) (r : ℕ)
    (i : Fin n) (d : ℕ) :
    gridGate m bits (header b) ((gridIndices x).take r) i.val d = baseCodec.encode m
      (prefixGate (scalarGrid m) (allowedSet bits) b.2 x (Table.chosen (Table.rep b.1) r)
        (classOf (Table.rep b.1) i) d) := by
  subst n
  obtain ⟨seen,point⟩ := gridArrow_eq b x r i
  rw [gridGate,gridIndices,header_side,prefixGate]
  dsimp only
  split
  next yes =>
    have member := seen.mp yes
    rw [ite_eq_left member,point member,gateAt,Fourier.Grid.gate,scalarPoint_eq,
      ZMod.natCast_zmod_val,scalarNormal_eq,gridTest_eq,baseCodec.pow_eq,
      baseCodec.mul_eq,baseCodec.mul_eq]
  next no =>
    rw [ite_eq_right (mt seen.mpr no),Strip.indicator,baseCodec.nat_eq]
    simp only [Bool.and_eq_true,bit_iff,decide_eq_true_eq,sideSet,Finset.mem_filter]

theorem gridGate_time {X : Type} {src : X ↪ List Bool}
    {m i d : X → ℕ} {bits : X → List Bool} {h : X → Header} {u : X → List ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hb : ComputableInPolyTime bits src encBits)
    (hh : ComputableInPolyTime h src encHeader) (hu : ComputableInPolyTime u src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => gridGate (m x) (bits x) (h x) (u x) (i x) (d x))
      src (encList encNat) := by
  have n := length_bits.comp hb
  have side := listGetDWithInput (bitsToList.comp hh.snd') hi false
  have x := gridArrow_time n hh hu hi
  have test := gridTest_time hm hb side x.snd'
  have highSide := unary_lt' (unary_div' (unary_sub' n (const 1)) (const 2)) hd
  have ok := bool_and' (listGetDWithInput (bitsToList.comp hb) hd false) (decide_eq' highSide side)
  exact x.fst'.ite (baseCodec.mul_poly hm (baseCodec.mul_poly hm (scalarNormal_time hm) test)
    (baseCodec.pow_poly hm (scalarPoint_time hm x.snd') hd))
    (baseCodec.nat_poly hm (ok.ite (const 1) (const 0)))

end GraphCounting.Wilf.Degrees.Reserve.Machine
