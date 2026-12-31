module

public import GraphCounting.Wilf.DegreeReserveFloor

/-! # Counting completions of assigned stars

Prescribed placements shift the base for each row. Apply the strip
table to the remaining star names, then multiply over the later blocks.
This is the completion count used for the rank in §12.1.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve

open Finset Insertion Insertion.Strip
open scoped Classical

section OneBlock

variable {a : ℕ} {ι : Type} [Fintype ι] (test : Fin a → ℕ → Prop)
    (fixed : ι → Prop) (which : ι → Fin a)

def passes (g : ι → Fin a) := ∀ i, test i (hits g i)

def shifted (i : Fin a) (r : ℕ) :=
  test i (hits (fun j : {v // fixed v} => which j.val) i + r)

private theorem split_hits (f : ι → Fin a) (i : Fin a) :
    hits f i = hits (fun j : {v // fixed v} => f j.val) i +
      hits (fun j : {v // ¬ fixed v} => f j.val) i := by
  simp only [hits,card_filter]
  rw [← Equiv.sum_comp (Equiv.sumCompl fixed), Fintype.sum_sum_type]
  rfl

abbrev Completing :=
  {f : {g : ι → Fin a // passes test g} // ∀ v, fixed v → f.val v = which v}

private def join (g : {v // ¬fixed v} → Fin a) (v : ι) :=
  if h : fixed v then which v else g ⟨v,h⟩

private theorem shift_iff (f : ι → Fin a) (eq : ∀ v, fixed v → f v = which v) :
    passes test f ↔ ∀ i, shifted test fixed which i
      (hits (fun j : {v // ¬fixed v} => f j.val) i) := by
  unfold passes shifted
  have e : (fun j : {v // fixed v} => f j.val) =
      (fun j : {v // fixed v} => which j.val) := funext fun j => eq j.val j.property
  exact forall_congr' fun i => by rw [split_hits fixed f i,e]

private def completions : Completing test fixed which ≃
    {g : {v // ¬fixed v} → Fin a // ∀ i, shifted test fixed which i (hits g i)} where
  toFun f := ⟨fun j => f.val.val j.val,
    (shift_iff test fixed which _ f.property).mp f.val.property⟩
  invFun g :=
    let ok : ∀ v, fixed v → join fixed which g.val v = which v := fun _ h => dite_eq_left h
    ⟨⟨join fixed which g.val,(shift_iff _ _ _ _ ok).mpr (by
      have e : (fun j : {v // ¬fixed v} => join fixed which g.val j.val) = g.val :=
        funext fun j => dite_eq_right j.property
      rw [e]; exact g.property)⟩,ok⟩
  left_inv f := by
    refine Subtype.ext (Subtype.ext (funext fun v => ?_))
    change join _ _ _ v = _
    by_cases h : fixed v
    · rw [join,dite_eq_left h,f.property _ h]
    · exact dite_eq_right h
  right_inv g := Subtype.ext (funext fun v => dite_eq_right v.property)

def blockCount :=
  let r := Fintype.card {v // ¬ fixed v}
  rowTable r a (fun i j => if shifted test fixed which i j then 1 else 0) (Fin.last r)

theorem blockCount_eq :
    blockCount test fixed which = Nat.card (Completing test fixed which) := by
  rw [Nat.card_congr (completions test fixed which)]
  simp only [blockCount,rowTable_eq,Fin.val_last]
  exact table_test a (shifted test fixed which) _

end OneBlock

variable {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {S : Finset ℕ} {P : Pattern side a} {I : Finset (Block side a)}

abbrev Slot (P : Pattern side a) (I : Finset (Block side a)) :=
  Σ B : {B // B ∉ I}, Stars P B.val

def word (l : Later S P I) (v : Slot P I) := (l v.1).val v.2

def prefixCount (S : Finset ℕ) (fixed : Slot P I → Prop) (which : Slot P I → Fin a) :=
  ∏ B : {B // B ∉ I}, blockCount (rowTest S P B.val)
    (fun v => fixed ⟨B,v⟩) (fun v => which ⟨B,v⟩)

theorem prefixCount_eq (fixed : Slot P I → Prop) (which : Slot P I → Fin a) :
    prefixCount S fixed which = Nat.card {l : Later S P I // ∀ v, fixed v → word l v = which v} := by
  let cond (B : {B // B ∉ I}) (f : Choice S P B.val) :=
    ∀ v, fixed ⟨B,v⟩ → f.val v = which ⟨B,v⟩
  have split : {l : Later S P I // ∀ v, fixed v → word l v = which v} ≃
      (∀ B, {f : Choice S P B.val // cond B f}) :=
    (Equiv.subtypeEquivRight (fun l => show (∀ v, fixed v → word l v = which v) ↔
      ∀ B, cond B (l B) from ⟨fun h B v => h ⟨B,v⟩,fun h v => h v.1 v.2⟩)).trans
        Equiv.subtypePiEquivPi
  rw [Nat.card_congr split,Nat.card_pi,prefixCount]
  exact prod_congr rfl fun _ _ => blockCount_eq _ _ _

end GraphCounting.Wilf.Degrees.Reserve
