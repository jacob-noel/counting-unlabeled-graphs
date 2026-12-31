module

public import GraphCounting.Wilf.DegreeReservePack
public import GraphCounting.Wilf.DegreeScanPaint

/-! # Reading the middle square from a floor position

Writing the unranked word leaves the original initial stars in place.
Restriction to the middle square discards all those choices. This is
why the decoder may start with any realization of the given pattern.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Layout.Machine

def readMiddle (bits : List Bool) (n s T a d : ℕ) (U : Board) (r : ℕ) : Board :=
  middle s T (paint n s a d U (boardUnrank bits n s a d U r))

noncomputable section

open Insertion Insertion.Strip Layout
open scoped Classical

variable {n s T a k d : ℕ} (p : Params n s T a k d)
  (R : Record (Layout.side n d) a)

private def replaceLater {S : Finset ℕ} (l : Later S R.1 p.initial) : Assignment R.1 :=
  fun B => if h : B ∈ p.initial then R.2 B else (l ⟨B,h⟩).val

private theorem replaceLater_word {S : Finset ℕ} (l : Later S R.1 p.initial) :
    letters l = (slots R.1 p.initial).map
      (fun u => (replaceLater p R l u.1.val u.2).val) := by
  apply List.map_congr_left
  intro u _
  simp only [word,replaceLater,dite_eq_right u.1.property]

private theorem replaceLater_middle {S : Finset ℕ} (l : Later S R.1 p.initial) :
    middle s T (drawing ⟨R.1,replaceLater p R l⟩) =
      board (middleGraph (by have := p.height; omega) p.middle l) := by
  rw [drawing,middle_eq p]
  apply congrArg board
  apply restriction_eq p.clear
  intro B h
  simp only [replaceLater,dite_eq_right h]

theorem readMiddle_eq {bits : List Bool} (len : bits.length = n) (j : Fin (Nat.card (Later (allowedSet bits) R.1 p.initial))) :
    readMiddle bits n s T a d (drawing R) j.val =
      board (middleGraph (by have := p.height; omega) p.middle
        ((ranks p (allowedSet bits) R.1).symm j)) := by
  rw [readMiddle,boardUnrank_eq p R len j,replaceLater_word p R,
    paint_eq p R.2 (replaceLater p R ((ranks p (allowedSet bits) R.1).symm j))
      (by intro B h; simp only [replaceLater,dite_eq_left h])]
  exact replaceLater_middle p R _

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
