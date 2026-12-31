module

public import GraphCounting.Wilf.DegreeReserveMiddle
public import GraphCounting.Wilf.DegreeReserveRestore
public import GraphCounting.Wilf.DegreeScanCompare

/-! # The image test for a floor position

The given realization U carries the pattern. Only the quotient of the
position controls its later stars. Only the residue enters the degree
test. A candidate must return to the same pattern and integer position.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine

/-- The reverse sweep returns its visit flag together with the
degree-checked graph. The two tests are proved separately. -/
def restoreChecked (n s T k d m : ℕ) (H : Board) (w : List ℕ) : Bool × Bool × Board :=
  if validDigits T m w then
    let out := candidate n s T k d H w
    (out.1,if checkDegrees T out.2 w then (true,out.2) else (false,[]))
  else (false,false,[])

def readCandidate (bits : List Bool) (n s T a k d m : ℕ) (U : Board) (z : ℕ) : Bool × Bool × Board :=
  let r := z / n^T
  if r < boardCount bits n s a d U then
    restoreChecked n s T k d m (readMiddle bits n s T a d U r) (degreeWord n T z)
  else (false,false,[])

def agrees (bits : List Bool) (n s T a k d : ℕ) (U : Board) (z : ℕ) (G : Board) : Bool :=
  let fresh := pack bits n s T a k d G
  samePattern n a d fresh.1 U && decide (fresh.2 = z)

def unpack (bits : List Bool) (n s T a k d m : ℕ) (U : Board) (z : ℕ) : Bool × Board :=
  let g := readCandidate bits n s T a k d m U z
  if g.1 && g.2.1 && agrees bits n s T a k d U z g.2.2 then g.2 else (false,[])

end GraphCounting.Wilf.Degrees.Reserve.Machine
