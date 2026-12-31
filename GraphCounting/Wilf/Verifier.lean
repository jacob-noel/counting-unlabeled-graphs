module

public import GraphCounting.Wilf.Certificate
public import GraphCounting.Counting
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Polynomial-time verification of an automorphism pair

The computation uses bounded scans on a list of bits. The finite tables
only enter the correctness proof, after fixing the certificate length.
-/

@[expose] public section

namespace GraphCounting.Wilf
namespace Certificate

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-- Select a matrix, then a row, then a column. -/
def read (n : ℕ) (w : List Bool) (b i j : ℕ) : Bool :=
  (listRow n i (listRow (n*n) b w)).getD j false

theorem read_eq {n : ℕ} (w : Fin (2 * (n * n)) → Bool)
    (b : Fin 2) (i j : Fin n) :
    read n (List.ofFn w) b.val i.val j.val = view n w b i j := by
  rw [read, listRow_eq_ofFn _ b, ofList_ofFn, listRow_eq_ofFn _ i, ofList_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [dite_eq_left j.isLt, Option.getD_some]
  rfl

def agrees (p q sameSource sameTarget edge image : Bool) : Bool :=
  !(p && q) || ((sameSource == sameTarget) && (edge == image))

private theorem agrees_iff (p q s t a b : Bool) :
    agrees p q s t a b = true ↔ (p = true → q = true →
      (s = true ↔ t = true) ∧ a = b) := by
  cases p <;> cases q <;> simp [agrees]

def upper (p lt : Bool) : Bool := !p || lt

private theorem upper_iff (p lt : Bool) :
    upper p lt = true ↔ (p = true → lt = true) := by
  cases p <;> simp [upper]

def verify (input : ℕ × List Bool) : Bool :=
  let n := input.1
  let A := read n input.2 0
  let P := read n input.2 1
  let vs := List.range n
  (vs.all fun i => vs.all fun j => upper (A i j) (decide (i < j))) &&
  (vs.all fun i => vs.any fun j => P i j) &&
  (vs.all fun i => vs.all fun j => vs.all fun k => vs.all fun l =>
    agrees (P i j) (P k l) (i == k) (j == l) (A i k || A k i) (A j l || A l j))

private theorem all_iff {n : ℕ} (p : ℕ → Bool) :
    (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
  simp [List.all_eq_true, Fin.forall_iff]

private theorem any_iff {n : ℕ} (p : ℕ → Bool) :
    (List.range n).any p = true ↔ ∃ i : Fin n, p i.val = true := by
  simp [List.any_eq_true, Fin.exists_iff]

theorem verify_iff {n : ℕ} (w : Fin (2 * (n * n)) → Bool) :
    verify (n, List.ofFn w) = true ↔ Valid (view n w 0) (view n w 1) := by
  have block0 := read_eq w 0
  have block1 := read_eq w 1
  simp only [Fin.val_zero, Fin.val_one] at block0 block1
  simp only [verify, Bool.and_eq_true, all_iff, any_iff, agrees_iff, beq_iff_eq,
    block0, block1, upper_iff, decide_eq_true_eq, Fin.val_inj]
  exact ⟨fun ⟨⟨s, t⟩, a⟩ => ⟨s, t, a⟩,
    fun h => ⟨⟨h.upper, h.total⟩, h.agrees⟩⟩

theorem verify_poly :
    ComputableInPolyTime verify (encProd encUnary encBits) encBool := by
  unfold verify agrees upper read
  dsimp only
  fun_prop

/-- The bit string of the two matrices has a unique mathematical interpretation. -/
theorem acceptCount_eq (n : ℕ) :
    acceptCount verify n (2 * (n * n)) = n.factorial * u n := by
  let accepted := {w : Fin (2 * (n * n)) → Bool // verify (n, List.ofFn w) = true}
  let pack (p : AutPairs n) : accepted :=
    ⟨(view n).symm (tables p), (verify_iff _).mpr ((valid_iff _).mpr
      ⟨p, ((view n).apply_symm_apply (tables p)).symm⟩)⟩
  have bij : Function.Bijective pack := by
    constructor
    · intro p q e
      exact tables_injective ((view n).symm.injective (congrArg Subtype.val e))
    · rintro ⟨w, hw⟩
      obtain ⟨p, hp⟩ := (valid_iff _).mp ((verify_iff _).mp hw)
      exact ⟨p, Subtype.ext ((view n).symm_apply_eq.mpr hp)⟩
  rw [← card_autPairs, Nat.card_congr (Equiv.ofBijective pack bij)]
  unfold accepted
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end Certificate

open Cslib.Complexity Turing.MultiTapeTM

/-- Labelled graph–automorphism pairs give the required unary counting function. -/
theorem factorial_mul_u_mem : (fun n => n.factorial * u n) ∈ SharpP₁ := by
  have len : ComputableInPolyTime (fun n : ℕ => 2 * (n * n)) encUnary encUnary := by
    fun_prop
  have eq : (fun n => n.factorial * u n) =
      fun n => acceptCount Certificate.verify n (2 * (n * n)) :=
    funext fun n => (Certificate.acceptCount_eq n).symm
  rw [eq]
  exact mem_SharpP_of_polyTime_length Certificate.verify_poly len

end GraphCounting.Wilf
