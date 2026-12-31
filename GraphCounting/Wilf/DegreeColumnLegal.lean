module

public import GraphCounting.Wilf.DegreeColumnCountTime
public import GraphCounting.Wilf.DegreeColumnLettersCorrect
public import GraphCounting.Wilf.DegreeColumnLettersTime

/-! # Recognizing a numeric prefix of one column

Complete the missing marks with zeros and put a star in row zero.
Re-encoding this mask tests the entire observed prefix, including its
padding. A legal prefix always admits that particular completion.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip

def completeMark (a : ℕ) (u : List ℕ) (r : ℕ) : Bool :=
  if u.getD 0 0 = 2 then false
  else if u.getD 0 0 = 3 then decide (r = 0)
  else (pairState a u r).getD false

def completedRows (a : ℕ) (u : List ℕ) : List ℕ :=
  (List.range a).filter (completeMark a u)

def columnLegal (a : ℕ) (u : List ℕ) : Bool :=
  decide ((markedStream a (completedRows a u)).take u.length = u)

section Correctness

open scoped Classical
variable {a : ℕ}

def completedMask (a : ℕ) (u : List ℕ) : Finset (Fin a) :=
  univ.filter fun r => completeMark a u r.val

private theorem reencode (a : ℕ) (u : List ℕ) :
    markedStream a (completedRows a u) = columnDigits (symbol (completedMask a u)) := by
  rw [columnDigits,List.map_ofFn]
  apply markedStream_eq _ _ _ (List.pairwise_lt_range.filter _)
  · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    symm
    refine card_bij (fun r _ => r.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
    · intro r mem
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr r.isLt,(mem_filter.mp mem).2⟩)
    · intro i mem
      obtain ⟨hi,mark⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
      exact ⟨⟨i,List.mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,mark⟩,rfl⟩
  · intro i
    simp [completedMask]

theorem accepts_completion (ha : 0 < a) (s : Symbol a) (k : ℕ) :
    (headPrefix s k).accepts (symbol (completedMask a ((columnDigits s).take k))) := by
  cases k with
  | zero => trivial
  | succ k =>
    cases s with
    | none =>
      rw [headPrefix,accepts_star]
      have eq : completedMask a ((columnDigits (a := a) none).take (k+1)) = {(⟨0,ha⟩ : Fin a)} := by
        ext r
        simp [completedMask,completeMark,columnDigits_eq,head,letterCode,← Fin.val_inj]
      rw [eq,card_singleton]
    | some m =>
      by_cases large : 2 ≤ m.val.card
      · rw [headPrefix,dite_eq_left large,accepts_pair]
        let i := (firstPair m.val large).choose
        let j := (firstPair m.val large).choose_spec.choose
        have eq : head (some m) = some (some (i,j)) := by rw [head,dite_eq_left large]
        have code : ((columnDigits (some m)).take (k+1)).getD 0 0 = 4 + (i.val*a+j.val) := by
          rw [columnDigits_eq,eq,List.take_succ_cons,List.getD_cons_zero,letterCode]
        have two : 4 + (i.val*a+j.val) ≠ 2 := by omega
        have three : 4 + (i.val*a+j.val) ≠ 3 := by omega
        intro r bit seen
        rw [completedMask,mem_filter,and_iff_right (mem_univ _),completeMark,code,
          ite_eq_right two,ite_eq_right three,
          pairState_eq _ k (firstPair m.val large).choose_spec.choose_spec.1 eq,seen]
        rfl
      · rw [headPrefix,dite_eq_right large,accepts_empty]
        ext r
        simp [completedMask,completeMark,columnDigits_eq,head,large,letterCode]

theorem columnLegal_iff (ha : 0 < a) (u : List ℕ) :
    columnLegal a u = true ↔
      ∃ s : Symbol a, ((List.ofFn (Insertion.Strip.letters s)).map letterCode).take u.length = u := by
  rw [columnLegal,decide_eq_true_eq,reencode]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨s,eq⟩
    change (columnDigits s).take u.length = u at eq
    have pass := accepts_completion ha s u.length
    rw [eq,headPrefix_iff] at pass
    refine Eq.trans ?_ eq
    rw [columnDigits,columnDigits,← List.map_take,← List.map_take,pass]

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {a r : X → ℕ} {u : X → List ℕ}

theorem completeMark_time (ha : ComputableInPolyTime a src encUnary)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary) :
    ComputableInPolyTime (fun x => completeMark (a x) (u x) (r x)) src encBool := by
  have first := listGetDWithInput hu (const 0) 0
  refine ite_decide (decide_eq' first (const 2)) (const false)
    (ite_decide (decide_eq' first (const 3)) (unary_beq hr (const 0)) ?_)
  exact pairState_apply_time (f := fun _ t => t.getD false) ha hu hr (const false)
    (snd src encBool)

theorem columnLegal_time (ha : ComputableInPolyTime a src encUnary)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => columnLegal (a x) (u x)) src encBool := by
  refine decide_eq' (listTakeWithInput (markedStream_time ha ?_) hu.length_list') hu
  apply filterWithInput (range.comp ha)
  have p := fst src encUnary
  exact completeMark_time (ha.comp p) (hu.comp p) (snd src encUnary)

end GraphCounting.Wilf.Degrees.Reserve.Machine
