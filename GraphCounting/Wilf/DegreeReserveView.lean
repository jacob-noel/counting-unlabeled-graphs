module

public import GraphCounting.Wilf.DegreeReserveGuard
public import GraphCounting.Wilf.DegreeReserveReadCorrect
public import GraphCounting.Wilf.DegreeReserveReadTime
import GraphCounting.Wilf.DegreeScanCompareTime

/-! # A common representation for floor positions

The type and sides determine the strip geometry. For work on the tape
we use the adjacency matrix obtained by putting every star in row zero.
The third field is the binary index below the floor. These are working
data during a computation, independent of the length of a guessed word.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Insertion Insertion.Strip Layout LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

abbrev View := Header × Board × ℕ
abbrev encView := encProd encHeader (encProd encBoard encNat)

def present (n a d : ℕ) (out : Board × ℕ) : View :=
  (identityHeader n d,resetStars n a d out.1,out.2)

def writeFloor (bits : List Bool) (n s T a k d : ℕ) (G : Board) :=
  present n a d (pack bits n s T a k d G)

def readFloor (bits : List Bool) (n s T a k d m : ℕ) (v : View) : Bool × Board :=
  if rightHeader n d v.1 then unpack bits n s T a k d m v.2.1 v.2.2 else (false,[])

section Time

variable {X : Type} {src : X ↪ List Bool} {bits : X → List Bool} {n s T a k d m : X → ℕ}
  {G : X → Board} {v : X → View}

theorem present_time {out : X → Board × ℕ} (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (ho : ComputableInPolyTime out src (encProd encBoard encNat)) :
    ComputableInPolyTime (fun x => present (n x) (a x) (d x) (out x)) src encView :=
  (identityHeader_time hn hd).prod ((resetStars_time hn ha hd ho.fst').prod ho.snd')

theorem writeFloor_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => writeFloor (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (G x))
      src encView :=
  present_time hn ha hd (pack_time hb hn hs hT ha hk hd hG)

theorem readFloor_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hm : ComputableInPolyTime m src encUnary) (hv : ComputableInPolyTime v src encView) :
    ComputableInPolyTime (fun x =>
      readFloor (bits x) (n x) (s x) (T x) (a x) (k x) (d x) (m x) (v x))
      src (encProd encBool encBoard) :=
  (rightHeader_time hn hd hv.fst').ite
    (unpack_time hb hn hs hT ha hk hd hm hv.snd'.fst' hv.snd'.snd') (const (false,[]))

end Time

noncomputable section

open scoped Classical

variable {n s T a k d m : ℕ} {S : Finset ℕ} {bits : List Bool}

/-- The same representation on all types of the table. -/
def view (ha : 0 < a) (z : Upper.Floor n a k S) : View :=
  let R : Record z.1.1.2 a := ⟨z.1.2.val,fun _ _ => ⟨0,ha⟩⟩
  (header z.1.1,board (realize z.1.1.2 a R).val,z.2.val)

theorem view_inj (ha : 0 < a) :
    Function.Injective (view (n := n) (k := k) (S := S) ha) := by
  rintro ⟨⟨b,⟨P,hP⟩⟩,i⟩ ⟨⟨c,⟨Q,hQ⟩⟩,j⟩ eq
  have same : b = c := header_inj (Prod.mk.inj eq).1
  subst c
  obtain ⟨graphs,num⟩ := Prod.mk.inj (Prod.mk.inj eq).2
  have records := (realize b.2 a).injective (Subtype.ext (board_injective graphs))
  have : P = Q := (Sigma.mk.inj records).1
  subst Q
  exact congrArg (Sigma.mk _) (Fin.ext num)

private theorem view_inTable {σ : Equiv.Perm (Fin n)} (ha : 0 < a) (t : Shape n)
    (rep : Table.rep t = σ) (b : Cycles σ → Bool) (x : Positions b a k S) :
    view ha (inTable t rep b x) =
      (header (packSides t rep b),board (realize b a ⟨x.1.val,fun _ _ => ⟨0,ha⟩⟩).val,x.2.val) := by
  subst σ
  rfl

variable (p : Params n s T a k d)

theorem view_identityFloor (x : Positions (side n d) a k S) (ha : 0 < a) :
    view ha (identityFloor (side n d) x) =
      (identityHeader n d,drawing (atZero p x.1.val),x.2.val) := by
  rw [identityFloor,view_inTable,← header_expected]
  rfl

variable (len : bits.length = n) (hk : k ∈ allowedSet bits) (hd : d ∈ allowedSet bits)
    (bound : ∀ r ∈ allowedSet bits, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))
    (size : ∑ i, beta n s T k d i = 2*m)

include len

theorem writeFloor_eq (g : Reflection.FixedSize T m) (ha : 0 < a) :
    writeFloor bits n s T a k d (board g.val) =
      view ha (injection p hk hd bound capacity size g) := by
  change _ = view ha (address p hk hd bound capacity size g)
  rw [writeFloor,pack_eq p len hk hd bound capacity size g,
    ← coordinates_address,view_identityFloor p]
  simp only [present,resetStars_eq p]
  rfl

theorem readFloor_eq (z : Upper.Floor n a k (allowedSet bits)) (ha : 0 < a) :
    readFloor bits n s T a k d m (view ha z) =
      report (inverse p hk hd bound capacity size z) := by
  by_cases h : rightHeader n d (header z.1.1) = true
  · obtain ⟨x,rfl⟩ := exists_identityFloor d z h
    rw [view_identityFloor p,readFloor]
    have id : rightHeader n d (identityHeader n d) = true := by simp [rightHeader]
    simp only [id,ite_true]
    exact unpack_eq p len hk hd bound capacity size x (atZero p x.1.val).2
  · have miss : inverse p hk hd bound capacity size z = none := by
      cases e : inverse p hk hd bound capacity size z with
      | none => rfl
      | some g =>
        have same := (inverse_eq p hk hd bound capacity size z g).mp e
        apply False.elim
        apply h
        rw [← same]
        exact rightHeader_identityFloor d (coordinates p hk hd bound capacity size g)
    rw [readFloor,miss]
    exact ite_eq_right h

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
