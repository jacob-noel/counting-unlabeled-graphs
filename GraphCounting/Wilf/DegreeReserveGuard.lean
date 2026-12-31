module

public import GraphCounting.Wilf.DegreeLayoutFloor
public import GraphCounting.Wilf.DegreeNetwork
public import GraphCounting.Wilf.DegreeReflectionTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Recognizing the identity positions of §12.1

The first field lists the representative's images in label order.
The second gives a side bit at each label, repeating a cycle's bit
on all of its vertices. Comparing these fields identifies the
dependent index before the pattern or the integer position is read.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Layout Insertion Insertion.Strip LocalDivision.Unrestricted

abbrev Header := List ℕ × List Bool

def identityHeader (n d : ℕ) : Header :=
  (List.range n,(List.range n).map fun i => decide (i = n-1 ∧ (n-1)/2 < d))

def rightHeader (n d : ℕ) (b : Header) : Bool :=
  decide (b = identityHeader n d)

noncomputable section

variable {n a k : ℕ} {S : Finset ℕ} {σ : Equiv.Perm (Fin n)}

def header (b : Table.Sides n) : Header :=
  (List.ofFn fun i => (Table.rep b.1 i).val,Table.cycleWord (Table.rep b.1) b.2)

theorem header_inj : Function.Injective (header (n := n)) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ eq
  obtain ⟨images,bits⟩ := Prod.mk.inj eq
  have rep : Table.rep s = Table.rep t := by
    ext i
    exact congrFun (List.ofFn_injective images) i
  have same : s = t := Subtype.ext (by rw [← Table.type_rep s,← Table.type_rep t,rep])
  subst t
  have sides : b = c := Table.cycleWord_injective (Table.rep s) bits
  rw [sides]

/-- Transport a concrete side assignment to the chosen representative. -/
def packSides (s : Shape n) (rep : Table.rep s = σ) (b : Cycles σ → Bool) :
    Table.Sides n := by
  subst σ
  exact ⟨s,b⟩

private theorem header_pack (s : Shape n) (rep : Table.rep s = σ) (b : Cycles σ → Bool) :
    header (packSides s rep b) = (List.ofFn fun i => (σ i).val,Table.cycleWord σ b) := by
  subst σ
  rfl

def expected (n d : ℕ) : Table.Sides n :=
  packSides (oneShape n) (representative n) (side n d)

theorem header_expected (n d : ℕ) :
    header (expected n d) = identityHeader n d := by
  rw [expected,header_pack,identityHeader]
  apply Prod.ext
  · symm
    simpa using Reflection.Machine.range_map (n := n) (f := id) (g := Fin.val) (fun _ => rfl)
  · exact (Reflection.Machine.range_map (fun i => (side_at d i).symm)).symm

theorem rightHeader_iff (d : ℕ) (b : Table.Sides n) :
    rightHeader n d (header b) = true ↔ b = expected n d := by
  rw [rightHeader,decide_eq_true_eq,← header_expected,header_inj.eq_iff]

private theorem inTable_sides (s : Shape n) (rep : Table.rep s = σ) (b : Cycles σ → Bool)
    (x : Positions b a k S) : (inTable s rep b x).1.1 = packSides s rep b := by
  subst σ
  rfl

private theorem inTable_of_sides (s : Shape n) (rep : Table.rep s = σ) (b : Cycles σ → Bool)
    (z : Upper.Floor n a k S) (eq : z.1.1 = packSides s rep b) :
    ∃ x : Positions b a k S, inTable s rep b x = z := by
  subst σ
  obtain ⟨⟨c,P⟩,i⟩ := z
  change c = ⟨s,b⟩ at eq
  subst c
  exact ⟨⟨P,i⟩,rfl⟩

theorem rightHeader_identityFloor (d : ℕ) (x : Positions (side n d) a k S) :
    rightHeader n d (header (identityFloor (side n d) x).1.1) = true :=
  (rightHeader_iff d _).mpr (inTable_sides (oneShape n) (representative n) (side n d) x)

theorem exists_identityFloor (d : ℕ) (z : Upper.Floor n a k S)
    (h : rightHeader n d (header z.1.1) = true) :
    ∃ x : Positions (side n d) a k S, identityFloor (side n d) x = z :=
  inTable_of_sides (oneShape n) (representative n) (side n d) z ((rightHeader_iff d _).mp h)

end

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encHeader := encProd (encList encUnary) encBits

variable {X : Type} {src : X ↪ List Bool} {n d : X → ℕ}

theorem identityHeader_time (hn : ComputableInPolyTime n src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => identityHeader (n x) (d x)) src encHeader := by
  apply (range.comp hn).prod
  apply mapToBitsWithInput (range.comp hn)
  have p := fst src encUnary
  have last := (unary_sub' hn (const 1)).comp p
  exact decide_and (unary_beq (snd src encUnary) last)
    (unary_lt' (unary_div' last (const 2)) (hd.comp p))

theorem rightHeader_time {b : X → Header}
    (hn : ComputableInPolyTime n src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hb : ComputableInPolyTime b src encHeader) :
    ComputableInPolyTime (fun x => rightHeader (n x) (d x) (b x)) src encBool :=
  decide_eq' hb (identityHeader_time hn hd)

end GraphCounting.Wilf.Degrees.Reserve.Machine
