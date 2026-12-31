module
public import GraphCounting.Wilf.InsertionLowerLoss
public import GraphCounting.Wilf.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Computing the branch test (§12.3)

The number of available bits comes from a binomial coefficient, and the
test for the pattern ranks uses the cleared integer powers of §12.3.
No choice of a real approximation or of an asymptotic cutoff is needed.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion

instance Strip.decidableFits (n k r : ℕ) : Decidable (Strip.fits n k r) := by
  unfold Strip.fits
  infer_instance

namespace Lower

open Strip Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {enc : X ↪ List Bool} {n k T m r w : X → ℕ}

theorem pairs_poly (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => (n x).choose 2) enc encUnary := by
  simp only [Nat.choose_two_right]
  exact unary_div' (unary_mul' hn (unary_sub' hn (const 1))) (const 2)

theorem width_poly (hT : ComputableInPolyTime T enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => width (T x) (m x)) enc encUnary :=
  unary_sub' (binary_size.comp (binary_choose' (pairs_poly hT) hm)) (const 1)

theorem fits_poly (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => decide (fits (n x) (k x) (r x))) enc encBool := by
  have j := unary_sub' hn (const 1)
  have c := unary_to_binary.comp (unary_sub' j hk)
  have p := unary_mul' (const 2) (pairs_poly hn)
  have q := unary_mul' hn hk
  have num := binary_mul' (binary_pow' (unary_to_binary.comp j) p) (binary_pow' c q)
  have den := binary_mul' (binary_pow' c p) (binary_pow' (unary_to_binary.comp hk) q)
  have left := binary_pow' (const 2) (unary_mul' (const 576) hn)
  have right := binary_pow' (const 2) (unary_mul' (const 48) hr)
  exact binary_le' (binary_mul' left (binary_pow' num (const 23)))
    (binary_mul' right (binary_pow' den (const 23)))

def test (n k T m w : ℕ) : Bool :=
  decide (w ≤ width T m ∧ fits n k (width T m - w))

theorem test_poly (hn : ComputableInPolyTime n enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hT : ComputableInPolyTime T enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun x => test (n x) (k x) (T x) (m x) (w x)) enc encBool := by
  have b := width_poly hT hm
  exact decide_and (unary_le' hw b) (fits_poly hn hk (unary_sub' b hw))

theorem width_limit {T m : ℕ} (hm : m ≤ T.choose 2) :
    2^width T m ≤ (T.choose 2).choose m ∧ width T m ≤ T.choose 2 := by
  have h := (rank_width (Nat.choose_pos hm)).1
  exact ⟨h,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans (Nat.choose_le_two_pow _ _))⟩

/-- A uniform threshold for the padded widths in §11.4. -/
def cutoff : ℕ := (12*(24*(60+279)))^2

theorem Middle.test_large {n k s T m w : ℕ} {load : Fin T → ℕ}
    (p : Middle n k s T m load) (budget : s*k*height n k ≤ 15*n*n.size)
    (overhead : w ≤ 30*n*(n.size+1)) (large : cutoff ≤ k) :
    test n k T m w = true := by
  have hn : 0 < n := by have := p.order; omega
  have h : n.size + 1 ≤ 2*n.size := by have := Nat.size_pos.mpr hn; omega
  unfold test
  apply decide_eq_true
  apply p.fits_eventually (C := 60) budget _ large
  exact overhead.trans ((Nat.mul_le_mul_left (30*n) h).trans_eq (by ring))

end Lower

end GraphCounting.Wilf.Insertion
