module

public import GraphCounting.Wilf.DegreeTypeHeader

/-! # Class size from the standard permutation

A consecutive cycle has exactly one weak descent, from the last
vertex of the block to the first. Their inclusive distance recovers
the length, including length one. The resulting list supplies the
centralizer calculation of §10.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Consecutive Membership.PartitionWord
open Turing.MultiTapeTM ComputableInPolyTime

def closingLength (images : List ℕ) (i : ℕ) : List ℕ :=
  let j := images.getD i 0
  if j ≤ i then [i+1-j] else []

def typeMass (n : ℕ) (h : Header) : ℕ :=
  Membership.M n ((List.range n).flatMap (closingLength h.1))

theorem typeMass_time {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {h : X → Header}
    (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) :
    ComputableInPolyTime (fun x => typeMass (n x) (h x)) src encNat := by
  apply binary_div' (binary_factorial.comp hn)
  apply centralizer_poly
  apply flatMapWithInput (range.comp hn)
  have i := snd src encUnary
  have j := listGetDWithInput (hh.fst'.comp (fst src encUnary)) i 0
  exact ite_decide (unary_le' j i) (cons' (unary_sub' (unary_add' i (const 1)) j)
    (const [])) (const [])

variable {n : ℕ}

private theorem contribution (L : List ℕ) (size : L.sum = n)
    (i : Fin L.length) (j : Fin L[i.val]) :
    closingLength (List.ofFn fun v => (perm L size v).val) (labels L size ⟨i,j⟩).val =
      if j.val + 1 = L[i.val] then [L[i.val]] else [] := by
  rw [closingLength,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (labels L size ⟨i,j⟩).isLt),
    List.getElem_ofFn]
  simp only [perm_val,labels_val,nextLabel_eq]
  simp only [label]
  by_cases e : j.val + 1 = L[i.val]
  · rw [ite_eq_left e, e, Nat.mod_self]
    simp [Nat.add_assoc, e]
  · rw [ite_eq_right e, Nat.mod_eq_of_lt (show j.val + 1 < L[i.val] by omega)]
    exact ite_eq_right (by omega)

private theorem as_sum (f : ℕ → List ℕ) (l : List ℕ) :
    (l.flatMap f : Multiset ℕ) = (l.map fun i => (f i : Multiset ℕ)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, List.map_cons, List.sum_cons]

/-- Only the last vertex of each interval contributes a part. -/
theorem closingLengths_eq (L : List ℕ) (size : L.sum = n) (pos : ∀ j ∈ L, 0 < j) :
    ((List.range n).flatMap (closingLength (List.ofFn fun v => (perm L size v).val)) :
      Multiset ℕ) = (L : Multiset ℕ) := by
  rw [as_sum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range,
    ← Equiv.sum_comp (labels L size),Fintype.sum_sigma]
  have parts : (∑ i : Fin L.length, ({L[i.val]} : Multiset ℕ)) = (L : Multiset ℕ) := by
    rw [← List.sum_ofFn]
    change (List.ofFn ((fun j => ({j} : Multiset ℕ)) ∘ L.get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
    exact Multiset.sum_map_singleton (L : Multiset ℕ)
  refine Eq.trans ?_ parts
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := pos _ (List.getElem_mem i.isLt)
  let last : Fin L[i.val] := ⟨L[i.val]-1,by omega⟩
  rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
  · rw [contribution,ite_eq_left (show last.val + 1 = L[i.val] by dsimp [last]; omega)]
    rfl
  · intro j _ ne
    have h : j.val + 1 ≠ L[i.val] := fun e => ne (Fin.ext (by dsimp [last]; omega))
    rw [contribution,ite_eq_right h]
    rfl

theorem typeMass_eq (b : Table.Sides n) :
    typeMass n (header b) = Membership.M n (fullType (Table.rep b.1)) := by
  simp only [typeMass,header,Table.rep_eq]
  rw [closingLengths_eq _ _ (lengths_pos b.1),type_perm _ _ (lengths_pos b.1)]

end GraphCounting.Wilf.Degrees.Reserve.Machine
