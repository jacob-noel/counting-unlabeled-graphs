module

public import GraphCounting.Wilf.DegreeWindow

/-! # Recovering the binary rank of a middle graph

Besides checking the rank bound, reconstruct the graph at the proposed
rank and compare it to the supplied board. This gives an exact image test
using only the forward embedding of the binary words.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine

noncomputable def report {T m : ℕ} : Option (Reflection.FixedSize T m) → Bool × Board
  | none => (false,[])
  | some g => (true,board g.val)

def extract (T m b : ℕ) (r : Bool × Board) : Bool × ℕ :=
  let i := Binomial.rankGraph T r.2
  if r.1 && decide (i < 2^b) && decide (Binomial.makeGraph T m i = r.2) then
    (true,i)
  else (false,0)

open Insertion Insertion.Strip LocalDivision Cslib.BitString

variable {n k s T d m : ℕ} {S : Finset ℕ}

private theorem make_middle (hm : m ≤ T.choose 2) (w : Word (Lower.width T m)) :
    Binomial.makeGraph T m (equivFin (Lower.width T m) w).val =
      board (middleGraphs hm w).val := by
  rw [Binomial.makeGraph_eq]
  rfl

private theorem extract_middle (hm : m ≤ T.choose 2) (w : Word (Lower.width T m)) :
    extract T m (Lower.width T m) (report (some (middleGraphs hm w))) =
      (true,(equivFin (Lower.width T m) w).val) := by
  simp [extract,report,middleGraphs_read,binaryValue_reverse_ofFn,make_middle hm]

theorem extract_eq (p : Layout.Params n s T (blockSize n k) k d)
    (hk : k ∈ S) (hd : d ∈ S) (bound : ∀ r ∈ S, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ (blockSize n k).factorial ^ (s/blockSize n k * (k/2)))
    (size : ∑ i, Layout.beta n s T k d i = 2*m)
    (z : Upper.Floor n (blockSize n k) k S) :
    extract T m (Lower.width T m) (report (inverse p hk hd bound capacity size z)) =
      match readBits p hk hd bound capacity size z with
      | none => (false,0)
      | some w => (true,(equivFin (Lower.width T m) w).val) := by
  have hm := (p.middle_data size).edge_limit
  cases word : readBits p hk hd bound capacity size z with
  | some w =>
    have good := (readBits_eq p hk hd bound capacity size z w).mp word
    rw [(inverse_eq p hk hd bound capacity size z (middleGraphs hm w)).mpr good]
    exact extract_middle hm w
  | none =>
    cases graph : inverse p hk hd bound capacity size z with
    | none => simp [report,extract]
    | some g =>
      let i := Binomial.rankGraph T (board g.val)
      have bad : ¬ (i < 2^Lower.width T m ∧ Binomial.makeGraph T m i = board g.val) := by
        rintro ⟨lt,eq⟩
        let w := (equivFin (Lower.width T m)).symm ⟨i,lt⟩
        have value : (equivFin (Lower.width T m) w).val = i := by simp [w]
        have same : middleGraphs hm w = g := by
          apply Subtype.ext
          apply board_injective
          rw [← make_middle hm,value,eq]
        have found := (inverse_eq p hk hd bound capacity size z (middleGraphs hm w)).mp
          (by rw [same,graph])
        have good := (readBits_eq p hk hd bound capacity size z w).mpr found
        rw [word] at good
        contradiction
      simp only [report,extract,Bool.and_eq_true,true_and]
      exact ite_eq_right fun h => bad ⟨of_decide_eq_true h.1,of_decide_eq_true h.2⟩

open Turing.MultiTapeTM ComputableInPolyTime

theorem extract_time {X : Type} {src : X ↪ List Bool} {T m b : X → ℕ}
    {r : X → Bool × Board} (hT : ComputableInPolyTime T src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hb : ComputableInPolyTime b src encUnary)
    (hr : ComputableInPolyTime r src (encProd encBool encBoard)) :
    ComputableInPolyTime (fun x => extract (T x) (m x) (b x) (r x)) src
      (encProd encBool encNat) := by
  have rank := Binomial.rankGraph_time hT hr.snd'
  have bound := binary_lt' rank (binary_pow' (const 2) hb)
  have check := decide_eq' (Binomial.makeGraph_time hT hm rank) hr.snd'
  exact (bool_and' (bool_and' hr.fst' bound) check).ite
    ((const true).prod rank) (const (false,0))

end GraphCounting.Wilf.Degrees.Reserve.Machine
