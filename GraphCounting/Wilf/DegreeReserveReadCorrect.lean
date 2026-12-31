module

public import GraphCounting.Wilf.DegreeReserveRead
public import GraphCounting.Wilf.DegreeReserveBinary

/-! # Exactness of the image test

The comparison is with the inverse of the original injection, including
failure on unused indices. A floor position is represented here by any
drawing of its pattern and the value of its dependent integer index.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Insertion Insertion.Strip Layout
open scoped Classical

variable {n s T a k d m : ℕ} {bits : List Bool} (p : Params n s T a k d)
    (len : bits.length = n) (hk : k ∈ allowedSet bits) (hd : d ∈ allowedSet bits)
    (bound : ∀ r ∈ allowedSet bits, min r (n-1-r) ≤ k)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))
    (size : ∑ i, beta n s T k d i = 2*m)
    (x : Positions (side n d) a k (allowedSet bits)) (f : Assignment x.1.val)

private def restoreSpec (n s k d : ℕ) (H : SimpleGraph (Fin T)) (u : Reflection.Profile T) :
    Option (Reflection.FixedSize T m) :=
  if test : (∀ i, u i < T) ∧ ∑ i, u i = 2*m then
    let G := Reflection.recover (beta n s T k d) u H
    if h : Reflection.degrees G = u then some ⟨G,size_of_degrees h test.2⟩ else none
  else none

include p size in
private theorem restoreChecked_eq (H : SimpleGraph (Fin T)) (u : Reflection.Profile T) :
    (restoreChecked n s T k d m (board H) (List.ofFn u)).2 =
      report (restoreSpec (m := m) n s k d H u) := by
  simp only [restoreSpec,restoreChecked,validDigits_iff]
  split
  next ok =>
    simp only [candidate_eq p size H u ok,checkDegrees_iff]
    split <;> rfl
  next => rfl

include len size in
theorem readCandidate_eq :
    (readCandidate bits n s T a k d m (drawing ⟨x.1.val,f⟩) x.2.val).2 =
      report (readGraph p (m := m) (identityFloor (side n d) x)) := by
  have hn : 0 < n := by have := p.size; omega
  let R : Record (side n d) a := ⟨x.1.val,f⟩
  unfold readGraph Params.read identityFloor
  simp only [read_inTable,Option.bind_eq_bind,Option.bind_some,decode,readCandidate]
  rw [boardCount_eq p R len]
  by_cases h : x.2.val / n^T < Nat.card (Later (allowedSet bits) x.1.val p.initial)
  · rw [ite_eq_left h,dite_eq_left h,degreeWord_eq hn,readMiddle_eq p R len ⟨x.2.val / n^T,h⟩]
    exact restoreChecked_eq p size _ _
  · rw [ite_eq_right h,dite_eq_right h]
    rfl

include len in
theorem agrees_iff (g : Reflection.FixedSize T m) :
    agrees bits n s T a k d (drawing ⟨x.1.val,f⟩) x.2.val (board g.val) = true ↔
      address p hk hd bound capacity size g = identityFloor (side n d) x := by
  rw [agrees,pack_eq p len hk hd bound capacity size g,
    ← coordinates_address,(identityFloor _).injective.eq_iff,coordinates_eq_iff]
  simp only [Bool.and_eq_true,samePattern_iff p,decide_eq_true_eq]
  rfl

include len in
private theorem visits_address (g : Reflection.FixedSize T m)
    (same : address p hk hd bound capacity size g = identityFloor (side n d) x) :
    (readCandidate bits n s T a k d m (drawing ⟨x.1.val,f⟩) x.2.val).1 = true := by
  have eq := (identityFloor (side n d)).injective
    ((coordinates_address p hk hd bound capacity size g).trans same)
  subst x
  let w := message p size g
  let P := (p.record w.1.val).1
  let R : Record (side n d) a := ⟨P,f⟩
  let choice := p.passes hk hd w.1
  let rank := ranks p (allowedSet bits) P
  let j := rank (tail p.initial choice)
  let z := (coordinates p hk hd bound capacity size g).2
  have quotient : z.val / n^T = j.val :=
    div_position rank choice (p.enough w.1.val) (by rw [p.initial_card]; exact capacity) w.2
  have digits : degreeWord n T z.val = List.ofFn (Reflection.degrees g.val) :=
    degreeWord_position p hk hd capacity size g
  have square : readMiddle bits n s T a d (drawing R) j.val = board w.1.val := by
    rw [readMiddle_eq p R len j]
    change board (middleGraph _ p.middle (rank.symm (rank (tail p.initial choice)))) = _
    rw [Equiv.symm_apply_apply,middleGraph_tail _ p.clear]
    exact congrArg board (p.recover _)
  have test : validDigits T m (List.ofFn (Reflection.degrees g.val)) = true :=
    (validDigits_iff _ _ _).mpr ⟨fun i => (Reflection.digits g.val i).isLt,
      (Reflection.fixed_mass size g).trans size⟩
  change (readCandidate bits n s T a k d m (drawing R) z.val).1 = true
  have lt : j.val < Nat.card (Later (allowedSet bits) R.1 p.initial) := j.isLt
  simp only [readCandidate,quotient,boardCount_eq p R len,ite_eq_left lt,
    square,digits,restoreChecked,test,ite_true,candidate,Layout.Machine.profile_eq]
  exact visits_forward (balanced _ _ _) (Reflection.fixed_mass size g)
    (fun _ => (Nat.sub_le _ _).trans p.room.le)

include len in
theorem unpack_eq :
    unpack bits n s T a k d m (drawing ⟨x.1.val,f⟩) x.2.val =
      report (inverse p hk hd bound capacity size (identityFloor (side n d) x)) := by
  simp only [unpack,readCandidate_eq p len size x f,inverse]
  cases readGraph p (m := m) (identityFloor (side n d) x) with
  | none => simp [report]
  | some g =>
    simp only [report,Option.bind_eq_bind,Option.bind_some,Bool.and_true,Bool.and_eq_true,
      agrees_iff p len hk hd bound capacity size x f g]
    by_cases same : address p hk hd bound capacity size g = identityFloor (side n d) x
    · simp only [same,visits_address p len hk hd bound capacity size x f g same,
        true_and,ite_true]
    · simp only [same,and_false,ite_false]

end GraphCounting.Wilf.Degrees.Reserve.Machine
