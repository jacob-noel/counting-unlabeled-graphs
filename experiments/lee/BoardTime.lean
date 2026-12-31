import BoardProg
import BoardSer

/-! # Polynomial-time canonical labeling on the verifier's matrix format

The input and output have the same dimensions. Hence the length
of the serialized input also pays for reading the entire answer.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost TM Cslib Turing.MultiTapeTM ComputableInPolyTime
open GraphCounting.Wilf.Degrees.Reflection.Machine (Board board board_injective encBoard)
open scoped Classical

variable {Δ : ℕ}

private def Represents (Δ : ℕ) (B : Board) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), B = board G ∧ ∀ v, G.degree v ≤ Δ

private def BoardAnswer (Δ : ℕ) (B C : Board) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), B = board G → C = board (simpleForm Δ G)

private theorem canonical_board {n : ℕ} (G : SimpleGraph (Fin n)) :
    BoardAnswer Δ (board G) (board (simpleForm Δ G)) := by
  intro m H eq
  have len := congrArg List.length eq
  simp only [board,List.length_ofFn] at len
  subst m
  rw [board_injective eq]

theorem simpleForm_poly (hd : 2 ≤ Δ) :
    ∃ f : Board → Board, ComputableInPolyTime f encBoard encBoard ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), (∀ v, G.degree v ≤ Δ) →
        f (board G) = board (simpleForm Δ G) := by
  obtain ⟨_,poly,runs⟩ := boardRuns hd
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp poly
  have hc : PolynomiallyBounded (fun L => c*(L+1)^d) := by fun_prop
  have size : PolynomiallyBounded (fun L : ℕ => L) := by fun_prop
  have compile := BitTime.program Machine.procedure (boardProg Δ)
    (fun _ _ => wf_boardProg Δ List.mem_cons_self) Ctx.empty.O hc size
    (Represents Δ) (BoardAnswer Δ)
  suffices ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ B, Represents Δ B → ∃ C, BoardAnswer Δ B C ∧ f (ser BoardTy B) = ser BoardTy C by
    obtain ⟨f,time,spec⟩ := this
    refine ⟨fun B => boardRead B.length (f (ser BoardTy B)),
      boardRead_poly id'.length_list' (time.comp boardSer_poly),?_⟩
    intro n G deg
    obtain ⟨C,ok,eq⟩ := spec _ ⟨n,G,rfl,deg⟩
    dsimp only
    rw [eq,ok G rfl,show (board G).length = n from List.length_ofFn]
    exact boardRead_ser _
  apply compile
  rintro _ ⟨n,G,rfl,deg⟩
  obtain ⟨tr,exec,charge,_⟩ := runs G deg
  rw [Trace.cost_empty] at charge
  refine ⟨_,tr,canonical_board G,exec,charge.trans ((bound _).trans ?_),?_⟩
  · rw [boardSer_length]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ ((Nat.le_mul_of_pos_right n (by omega : 0 < 2*n+2)).trans
        (Nat.le_succ _))) _)
  · rw [boardSer_length,boardSer_length]

end Placement

#print axioms Placement.simpleForm_poly
