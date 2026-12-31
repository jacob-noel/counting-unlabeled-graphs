module

public import GraphCounting.Wilf.DegreeWeightedOrbitCycles
public import GraphCounting.Wilf.DegreeWeightMarks
public import GraphCounting.Wilf.DegreeScanTime

/-! # Cycle weights outside the strips

During the grid split a cycle can already carry a Fourier weight.
Each cycle outside the rows contributes its weight once, evaluated at
the degree of a representative. The row tables supply the remaining
factors, so a row contributes the multiplicative identity here.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Reflection.Machine Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def weightedFixed (m n : ℕ) (h : Header) (G : Board) (blocks : List RowBlock)
    (f : ℕ → ℕ → List ℕ) : List ℕ :=
  cycleProduct m n h fun i =>
    if (blocks.flatMap Prod.snd).any fun r => decide (r = i)
    then baseCodec.nat m 1
    else f i (degree n G i)

section Correctness

open scoped Classical

variable {n a : ℕ} (m : ℕ) (b : Table.Sides n)

private theorem strip_labels (v : Fin n) :
    ((rowBlocks n a (header b)).flatMap Prod.snd).any (fun r => decide (r = v.val)) = true ↔
      classOf (Table.rep b.1) v ∈ Set.range (fun p : Block b.2 a × Fin a => row p.1 p.2) := by
  simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right,List.mem_flatMap,
    (rowBlocks_perm b a).mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨B,rfl⟩,h⟩
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
    exact ⟨(B,i),congrArg (classOf _) (Fin.ext eq)⟩
  · rintro ⟨⟨B,i⟩,eq⟩
    have same := fixed_class (on_side B i).1 eq
    exact ⟨rowBlock B,⟨B,rfl⟩,List.mem_ofFn.mpr ⟨i,congrArg Fin.val same⟩⟩

theorem weightedFixed_eq (R : Record b.2 a) (f : ℕ → ℕ → List ℕ)
    (g : Cycles (Table.rep b.1) → ℕ → Scalar m)
    (ok : ∀ (i : Fin n) (d : ℕ), f i.val d = baseCodec.encode m (g (classOf (Table.rep b.1) i) d)) :
    weightedFixed m n (header b) (matrixOf R) (rowBlocks n a (header b)) f =
      baseCodec.encode m (fixedWeight R.1 g) := by
  let rows := Set.range (fun p : Block b.2 a × Fin a => row p.1 p.2)
  let y := fun c => if c ∈ rows then (1 : Scalar m) else g c (degreeAt R.1 c 0)
  have product : (∏ c, y c) = fixedWeight R.1 g := by
    rw [← Equiv.prod_comp (cycles b.2 a),Fintype.prod_sum_type]
    have exempt (p : Block b.2 a × Fin a) : y (cycles b.2 a (.inl p)) = 1 :=
      ite_eq_left ⟨p,rfl⟩
    simp only [exempt,prod_const_one,one_mul]
    exact prod_congr rfl fun c _ => ite_eq_right c.property
  rw [weightedFixed,← product]
  apply cycleProduct_eq m b _ y
  intro i
  simp only [strip_labels b]
  split
  next h => rw [baseCodec.nat_eq,Nat.cast_one,show y _ = 1 from ite_eq_left h]
  next h =>
    let c : Other b.2 a := ⟨classOf (Table.rep b.1) i,h⟩
    rw [ok,matrixOf,degree_eq,← Cost.degree_at (realize b.2 a R).property (show _ = c.val from rfl),
      degree_other R.1 R.2 c]
    exact congrArg (baseCodec.encode m) (ite_eq_right h).symm

end Correctness

theorem weightedFixed_time {X : Type} {src : X ↪ List Bool} {m n : X → ℕ}
    {h : X → Header} {G : X → Board} {blocks : X → List RowBlock} {f : X → ℕ → ℕ → List ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hblocks : ComputableInPolyTime blocks src (encList encRowBlock))
    (hf : ComputableInPolyTime (fun p : X × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encProd src (encProd encUnary encUnary)) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedFixed (m x) (n x) (h x) (G x) (blocks x) (f x))
      src (encList encNat) := by
  apply cycleProduct_time hm hn hh
  have x := fst src encUnary
  have i := snd src encUnary
  have labels := flatMapWithInput (f := fun _ : X => fun B : RowBlock => B.2) hblocks
    (snd src encRowBlock).snd'
  have test := anyWithInput (test := fun p : X × ℕ => fun r => decide (r = p.2)) (labels.comp x)
    (decide_eq' (snd _ encUnary) (i.comp (fst _ encUnary)))
  have d := degree_time (hn.comp x) (hG.comp x) i
  exact test.ite (baseCodec.nat_poly (hm.comp x) (const 1)) (hf.comp (x.prod (i.prod d)))

end GraphCounting.Wilf.Degrees.Reserve.Machine
