module

public import GraphCounting.Wilf.DegreeScanCorrect
public import GraphCounting.Wilf.DegreeReserveDigitsTime
public import GraphCounting.Wilf.DegreeLayoutTime

/-! # Forward computation of the floor position (Lemma 12.1)

The first output is a realization of the identity pattern, available
as soon as the prescribed rows have been attached. The second output
is its binary index. Both refer to the same reflected graph.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Layout.Machine Turing.MultiTapeTM ComputableInPolyTime

def pack (bits : List Bool) (n s T a k d : ℕ) (G : Board) : Board × ℕ :=
  let H := send T (profile n s T k d) G
  let U := attach n s T k d H
  (U, n^T * boardRank bits n s a d U + degreeCode n T G)

theorem pack_time {X : Type} {src : X ↪ List Bool} {bits : X → List Bool}
    {n s T a k d : X → ℕ} {G : X → Board} (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => pack (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (G x))
      src (encProd encBoard encNat) := by
  have H := send_time hT (profile_time hn hs hT hk hd) hG
  have U := attach_time hn hs hT hk hd H
  have rank := boardRank_time hb hn hs ha hd U
  exact U.prod (binary_add' (binary_mul' (binary_pow' (unary_to_binary.comp hn) hT) rank)
    (degreeCode_time hn hT hG))

noncomputable section

open Insertion Insertion.Strip Layout
open scoped Classical

variable {n s T a k d m : ℕ} {bits : List Bool} (p : Params n s T a k d)
    (len : bits.length = n) (hk : k ∈ allowedSet bits) (hd : d ∈ allowedSet bits)
    (bound : ∀ r ∈ allowedSet bits, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))
    (size : ∑ i, beta n s T k d i = 2*m) (g : Reflection.FixedSize T m)

/-- The coordinates before the transport to the identity part of Table 11.1. -/
def coordinates : Positions (side n d) a k (allowedSet bits) :=
  let w := message p size g
  let f := p.passes hk hd w.1
  ⟨⟨(p.record w.1.val).1,retained bound f⟩,position (ranks p _ _) f (p.enough w.1.val)
    (by rw [p.initial_card]; exact capacity) w.2⟩

theorem coordinates_address :
    identityFloor (side n d) (coordinates p hk hd bound capacity size g) =
      address p hk hd bound capacity size g := rfl

include len in
theorem pack_eq :
    pack bits n s T a k d (board g.val) =
      (drawing (p.record (message p size g).1.val),
        (coordinates p hk hd bound capacity size g).2.val) := by
  have reflected : send T (profile n s T k d) (board g.val) =
      board (message p size g).1.val := by
    rw [profile_eq,send_eq]
    rfl
  have attached : attach n s T k d (board (message p size g).1.val) =
      drawing (p.record (message p size g).1.val) := by
    rw [attach_eq p,drawing,p.restore]
  simp only [pack,reflected,attached]
  rw [boardRank_eq p _ len (f := p.passes hk hd (message p size g).1) rfl,degreeCode_eq p size g]
  rfl

/-- Equality in dependent coordinates reduces to pattern and index equality. -/
theorem coordinates_eq_iff {S : Finset ℕ} (x y : Positions (side n d) a k S) :
    x = y ↔ x.1.val = y.1.val ∧ x.2.val = y.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rcases x with ⟨⟨P,hP⟩,i⟩
  rcases y with ⟨⟨Q,hQ⟩,j⟩
  intro h
  obtain ⟨rfl,eq⟩ : P = Q ∧ i.val = j.val := h
  exact congrArg (Sigma.mk _) (Fin.ext eq)

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
