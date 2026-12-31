module

public import GraphCounting.Wilf.DegreeTypeHeader
public import GraphCounting.Wilf.DegreeReserveView
public import GraphCounting.Wilf.DegreePositionFields

/-! # Parsing a floor position

A fixed-width header records the cycle type and sides. Two square
fields follow, one for the adjacency matrix and one for the binary
index. The decoded triple determines the original word whenever
the header is valid.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision Turing.MultiTapeTM ComputableInPolyTime

abbrev positionWidth (n : ℕ) := headerWidth n + (n*n + n*n)

def positionData (n : ℕ) (w : List Bool) : View :=
  let tail := w.drop (headerWidth n)
  (decodeHeader n (w.take (headerWidth n)), matrixField n (tail.take (n*n)),
    indexField (tail.drop (n*n)))

def positionHeader (n : ℕ) (w : List Bool) : Bool :=
  validHeader n (w.take (headerWidth n))

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}

theorem positionWidth_time : ComputableInPolyTime positionWidth encUnary encUnary := by
  have square := unary_mul' (id' (encIn := encUnary)) id'
  exact unary_add' headerWidth_time (unary_add' square square)

theorem positionData_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => positionData (n x) (w x)) src encView := by
  have size := headerWidth_time.comp hn
  have tail := bitsDropWithInput hw size
  have square := unary_mul' hn hn
  exact (decodeHeader_time hn (bitsTakeWithInput hw size)).prod
    ((matrixField_time hn (bitsTakeWithInput tail square)).prod
      (indexField_time (bitsDropWithInput tail square)))

theorem positionHeader_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => positionHeader (n x) (w x)) src encBool :=
  validHeader_time hn (bitsTakeWithInput hw (headerWidth_time.comp hn))

end Time

variable {n : ℕ}

private theorem cut_fields {a b : ℕ} (u : Word a) (v : Word b) :
    (List.ofFn (Fin.append u v)).take a = List.ofFn u ∧
    (List.ofFn (Fin.append u v)).drop a = List.ofFn v := by
  rw [List.ofFn_fin_append]
  exact ⟨by simpa only [List.length_ofFn] using
    (List.take_left (l₁ := List.ofFn u) (l₂ := List.ofFn v)),
    by simpa only [List.length_ofFn] using
      (List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v))⟩

theorem positionData_fields (u : Word (headerWidth n)) (v i : Word (n*n)) :
    positionData n (List.ofFn (Fin.append u (Fin.append v i))) =
      (decodeHeader n (List.ofFn u),matrixField n (List.ofFn v),indexField (List.ofFn i)) := by
  simp only [positionData,(cut_fields u (Fin.append v i)).1,(cut_fields u (Fin.append v i)).2,
    (cut_fields v i).1,(cut_fields v i).2]

theorem positionHeader_fields (u : Word (headerWidth n)) (v i : Word (n*n)) :
    positionHeader n (List.ofFn (Fin.append u (Fin.append v i))) =
      validHeader n (List.ofFn u) := by
  rw [positionHeader,(cut_fields _ _).1]

theorem split_position (w : Word (positionWidth n)) :
    ∃ (u : Word (headerWidth n)) (v i : Word (n*n)), w = Fin.append u (Fin.append v i) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (headerWidth n) (n*n+n*n)).surjective w
  obtain ⟨⟨v,i⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (n*n) (n*n)).surjective t
  exact ⟨u,v,i,rfl⟩

theorem positionData_inj (u v : Word (positionWidth n))
    (hu : positionHeader n (List.ofFn u) = true)
    (hv : positionHeader n (List.ofFn v) = true)
    (eq : positionData n (List.ofFn u) = positionData n (List.ofFn v)) : u = v := by
  obtain ⟨a,b,c,rfl⟩ := split_position u
  obtain ⟨a',b',c',rfl⟩ := split_position v
  rw [positionHeader_fields,validHeader_iff] at hu hv
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [positionData_fields,positionData_fields,decode_headerWord,decode_headerWord] at eq
  obtain ⟨head,tail⟩ := Prod.mk.inj eq
  obtain ⟨matrix,index⟩ := Prod.mk.inj tail
  rw [header_inj head,matrixField_inj n matrix,indexField_inj n index]

end GraphCounting.Wilf.Degrees.Reserve.Machine
