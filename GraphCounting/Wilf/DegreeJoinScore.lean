module

public import GraphCounting.Wilf.DegreeRowCopies

/-! # Common fields of the cycle and type joins

Both joins start at a complete row tuple. Their children are the
incoming edges of the calculation, so the signed difference is the
negative of the one used for the splits.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def rowTuple {n q : ℕ} (y : Tuple n (ZMod q)) := (List.ofFn y).map ZMod.val

def tupleValid (n q : ℕ) (ys : List ℕ) :=
  decide (ys.length = n+1) && rowDigits q ys

theorem rowTuple_injective {n q : ℕ} [NeZero q] :
    Function.Injective (rowTuple (n := n) (q := q)) :=
  (List.map_injective_iff.mpr (ZMod.val_injective q)).comp List.ofFn_injective

theorem tupleValid_iff {n q : ℕ} [NeZero q] (ys : List ℕ) :
    tupleValid n q ys = true ↔ ∃ y : Tuple n (ZMod q), rowTuple y = ys := by
  rw [tupleValid,Bool.and_eq_true,decide_eq_true_eq,rowDigits_iff]
  constructor
  · rintro ⟨size,w,rfl⟩
    rw [List.length_map] at size
    let y : Tuple n (ZMod q) := fun i => w.getD i.val 0
    have eq : List.ofFn y = w := by
      apply List.ext_getElem (by rw [List.length_ofFn,size])
      intro i _ hi
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi
    exact ⟨y,by rw [rowTuple,eq]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨by rw [rowTuple,List.length_map,List.length_ofFn],List.ofFn y,rfl⟩

def reverseScore (n q : ℕ) (edge : List ℕ → ℕ) (w : List ℕ) (i : ℕ) :=
  localScore n (-delta id edge q w) i

theorem reverseScore_eq {n q : ℕ} {β : Type} [Fintype β] (e : β ≃ Fin q)
    (f : List ℕ → ℕ) (F : List β → ℤ) (w : List β) (i : ℕ)
    (ok : ∀ v, v.length ≤ w.length + 1 → (f (v.map (Code.grid e)) : ℤ) = F v) :
    reverseScore n q f (w.map (Code.grid e)) i =
      localScore n (-(F w - ∑ j, F (w ++ [j]))) i :=
  congrArg (fun z => localScore n (-z) i) (delta_eq (project := id) e w f F ok)

section Time

variable {X : Type} {src : X ↪ List Bool} {n q i : X → ℕ} {ys w : X → List ℕ}
    {edge : X → List ℕ → ℕ}

theorem tupleValid_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary)
    (hy : ComputableInPolyTime ys src (encList encUnary)) :
    ComputableInPolyTime (fun x => tupleValid (n x) (q x) (ys x)) src encBool :=
  bool_and' (decide_eq' hy.length_list' (unary_add' hn (const 1))) (rowDigits_time hq hy)

theorem reverseScore_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary)
    (he : ComputableInPolyTime (fun y : X × List ℕ => edge y.1 y.2)
      (encProd src (encList encUnary)) encNat)
    (hw : ComputableInPolyTime w src (encList encUnary)) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => reverseScore (n x) (q x) (edge x) (w x) (i x)) src encIntBin :=
  localScore_time hn (intBin_neg.comp (delta_poly (project := fun _ : X => @id ℕ) (f := edge)
    (snd src encNat) id' he hq hw)) hi

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
