module

public import GraphCounting.Wilf.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex

/-! # The finitely many small graph orders in §10.3

For each bounded order we test whether the supplied word is an adjacency
matrix and compare it with every relabeling in its isomorphism class.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.FiniteGraphs

open Cslib.BitString Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

variable {n : ℕ}

def matrix (G : SimpleGraph (Fin n)) : Fin (n*n) → Bool :=
  blocksEquiv.symm fun i j => decide (G.Adj i j)

theorem matrix_injective : Function.Injective (matrix (n := n)) := by
  intro G G' e
  have h := blocksEquiv.symm.injective e
  exact SimpleGraph.ext (funext fun i => funext fun j => by
    simpa using congrArg (· = true) (congrFun (congrFun h i) j))

def words (q : Quotient (graphIso n)) :=
  (Finset.univ.filter fun G => Quotient.mk (graphIso n) G = q).image
    (fun G => List.ofFn (matrix G))

theorem nonempty (q : Quotient (graphIso n)) : (words q).Nonempty := by
  obtain ⟨G,rfl⟩ := Quotient.exists_rep q
  exact ⟨_, Finset.mem_image.mpr ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,rfl⟩⟩

def least (q : Quotient (graphIso n)) := (words q).min' (nonempty q)

theorem least_spec (q : Quotient (graphIso n)) :
    (∃ G, Quotient.mk (graphIso n) G = q ∧ List.ofFn (matrix G) = least q) ∧
      ∀ G, Quotient.mk (graphIso n) G = q → least q ≤ List.ofFn (matrix G) := by
  constructor
  · obtain ⟨G,h,e⟩ := Finset.mem_image.mp ((words q).min'_mem (nonempty q))
    exact ⟨G, (Finset.mem_filter.mp h).2, e⟩
  · exact fun G h => Finset.min'_le _ _ (Finset.mem_image.mpr
      ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

theorem least_injective : Function.Injective (least (n := n)) := by
  intro q q' e
  obtain ⟨G,hg,eg⟩ := (least_spec q).1
  obtain ⟨H,hh,eh⟩ := (least_spec q').1
  obtain rfl := matrix_injective (List.ofFn_injective (eg.trans (e.trans eh.symm)))
  exact hg.symm.trans hh

abbrev Small (bound : ℕ) := Σ n : Fin bound, Quotient (graphIso n.val)

/-- Compare the witness with every matrix in the class. Membership
excludes words strictly below the whole class, including malformed ones. -/
def compareClass (q : Quotient (graphIso n)) (w : List Bool) : Bool :=
  (words q).toList.any (fun v => decide (w = v)) &&
    (words q).toList.all (fun v => decide (w ≤ v))

theorem compareClass_iff (q : Quotient (graphIso n)) (w : List Bool) :
    compareClass q w = true ↔ w = least q := by
  simp only [compareClass, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,lower⟩
    exact le_antisymm (lower _ ((words q).min'_mem (nonempty q))) (Finset.min'_le _ _ hv)
  · rintro rfl
    exact ⟨⟨_,(words q).min'_mem (nonempty q),rfl⟩, fun v hv => Finset.min'_le _ v hv⟩

theorem compareClass_time (q : Quotient (graphIso n)) :
    ComputableInPolyTime (compareClass q) encBits encBool := by
  have mem := anyConst (encIn := encBits) (words q).toList
    (test := fun w v => decide (w = v)) (fun _ _ => decide_eq' id' (const _))
  have lower := allConst (encIn := encBits) (words q).toList
    (test := fun w v => decide (w ≤ v)) (fun _ _ => bits_lex_le.comp (id'.prod (const _)))
  exact bool_and' mem lower

def verify (bound : ℕ) (input : ℕ × List Bool) : Bool :=
  (Finset.univ : Finset (Small bound)).toList.any fun q =>
    decide (input.1 = q.1.val) && compareClass q.2 input.2

theorem verify_time (bound : ℕ) :
    ComputableInPolyTime (verify bound) (encProd encUnary encBits) encBool :=
  anyConst (Finset.univ : Finset (Small bound)).toList
    (test := fun (input : ℕ × List Bool) q =>
      decide (input.1 = q.1.val) && compareClass q.2 input.2)
    (fun q _ => bool_and' (decide_eq' (fst encUnary encBits) (const q.1.val))
      ((compareClass_time q.2).comp (snd encUnary encBits)))

theorem verify_iff {bound : ℕ} (hn : n < bound) (w : List Bool) :
    verify bound (n,w) = true ↔ ∃ q : Quotient (graphIso n), least q = w := by
  simp only [verify, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, compareClass_iff]
  constructor
  · rintro ⟨⟨⟨m,_⟩,q⟩,rfl,e⟩
    exact ⟨q,e.symm⟩
  · rintro ⟨q,e⟩
    exact ⟨⟨⟨n,hn⟩,q⟩,rfl,e.symm⟩

theorem count {bound : ℕ} (hn : n < bound) :
    acceptCount (verify bound) n (n*n) = u n := by
  let accepted := {w : Fin (n*n) → Bool // verify bound (n,List.ofFn w) = true}
  choose G _ spec using fun q : Quotient (graphIso n) => (least_spec q).1
  let pack (q : Quotient (graphIso n)) : accepted :=
    ⟨matrix (G q), (verify_iff hn _).mpr ⟨q, (spec q).symm⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · intro q q' e
      exact least_injective ((spec q).symm.trans
        ((congrArg (fun w : accepted => List.ofFn w.val) e).trans (spec q')))
    · rintro ⟨w, hw⟩
      obtain ⟨q,eq⟩ := (verify_iff hn _).mp hw
      exact ⟨q, Subtype.ext (List.ofFn_injective ((spec q).trans eq))⟩
  rw [u, Nat.card_congr (Equiv.ofBijective pack bij)]
  unfold accepted
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- The two lengths are combined before the final unique padding to a polynomial. -/
theorem membership {b : ℕ → ℕ} {V : ℕ × List Bool → Bool} {bound : ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hv : ComputableInPolyTime V (encProd encUnary encBits) encBool)
    (large : ∀ n ≥ bound, acceptCount V n (b n) = u n) : u ∈ SharpP₁ := by
  let width (n : ℕ) := if n < bound then n*n else b n
  let test (a : ℕ × List Bool) := if a.1 < bound then verify bound a else V a
  have time : ComputableInPolyTime test (encProd encUnary encBits) encBool :=
    ite_decide (unary_lt' (fst _ _) (const _)) (verify_time _) hv
  have length : ComputableInPolyTime width encUnary encUnary :=
    ite_decide (unary_lt' id' (const _)) (unary_mul' id' id') hb
  have e : (fun n => acceptCount test n (width n)) = u := by
    funext n
    by_cases h : n < bound
    · rw [show width n = n*n from ite_eq_left h]
      simpa only [acceptCount, test, ite_eq_left h] using count h
    · rw [show width n = b n from ite_eq_right h]
      simpa only [acceptCount, test, ite_eq_right h] using large n (le_of_not_gt h)
  rw [← e]
  exact mem_SharpP_of_polyTime_length time length

end GraphCounting.Wilf.FiniteGraphs
