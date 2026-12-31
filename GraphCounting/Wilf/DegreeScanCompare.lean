module

public import GraphCounting.Wilf.DegreeScanPaint

/-! # Comparing patterns without a preferred realization

The only choices forgotten by a pattern are the rows of singleton
columns. Set each of these to row zero. Starting at block zero
includes the initial blocks, whose assignments also have to be
forgotten for this comparison.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Layout Finset Insertion Insertion.Strip Reflection.Machine

def resetStars (n a d : ℕ) (G : Board) : Board :=
  paint n 0 a d G ((scan n 0 a d G).map fun _ => 0)

def samePattern (n a d : ℕ) (G H : Board) : Bool :=
  decide (resetStars n a d G = resetStars n a d H)

variable {n s T a k d : ℕ}

/-- Setting the initial length to zero leaves the sides and block
geometry unchanged. -/
private theorem allBlocks (p : Params n s T a k d) : Params n 0 (n-1) a k d where
  size := by have := p.size; omega
  large := p.large
  height := p.height
  multiple := dvd_zero a
  small := by simp
  mid := p.mid
  strip := p.strip
  last := p.last
  low := p.low
  parity := p.parity

theorem drawing_inj :
    Function.Injective (drawing (n := n) (a := a) (d := d)) := by
  intro R U h
  exact (realize (Layout.side n d) a).injective
    (Subtype.ext (board_injective h))

private theorem noInitial (p : Params n s T a k d) : (allBlocks p).initial = ∅ := by
  rw [← card_eq_zero,(allBlocks p).initial_card,Nat.zero_div]

def atZero (p : Params n s T a k d) (P : Pattern (Layout.side n d) a) :
    Record (Layout.side n d) a :=
  ⟨P,fun _ _ => ⟨0,by have := p.height; omega⟩⟩

private theorem zero_word (p : Params n s T a k d) (R : Record (Layout.side n d) a) :
    ((scan n 0 a d (drawing R)).map fun _ => 0) =
      (slots R.1 (allBlocks p).initial).map (fun u => ((atZero p R.1).2 u.1.val u.2).val) := by
  rw [scan_eq (allBlocks p) R,List.map_map]
  rfl

private theorem zero_iff (p : Params n s T a k d) (R U : Record (Layout.side n d) a) :
    drawing (atZero p R.1) = drawing (atZero p U.1) ↔ R.1 = U.1 := by
  constructor
  · intro h
    have e : atZero p R.1 = atZero p U.1 := drawing_inj h
    have same := congrArg (fun V : Record (Layout.side n d) a => V.1) e
    exact same
  · intro h
    rw [h]

theorem resetStars_eq (p : Params n s T a k d) (R : Record (Layout.side n d) a) :
    resetStars n a d (drawing R) = drawing (atZero p R.1) := by
  rw [resetStars,zero_word p R]
  apply paint_eq (allBlocks p) R.2 (atZero p R.1).2
  intro B h
  rw [noInitial p] at h
  exact (notMem_empty _ h).elim

theorem samePattern_iff (p : Params n s T a k d) (R U : Record (Layout.side n d) a) :
    samePattern n a d (drawing R) (drawing U) = true ↔ R.1 = U.1 := by
  rw [samePattern,decide_eq_true_iff,resetStars_eq p R,resetStars_eq p U]
  exact zero_iff p R U

end GraphCounting.Wilf.Degrees.Reserve.Machine
