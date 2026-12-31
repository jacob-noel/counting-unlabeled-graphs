module

public import GraphCounting.Wilf.DegreeLayoutGraph
public import GraphCounting.Wilf.DegreeReflectionMachine

/-! # Constructing and restricting the prescribed graph on a tape

The same consecutive intervals compute the adjacency tests and the
middle degree targets. Restriction takes the square with offset s.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout.Machine

open Reflection.Machine
open scoped Classical

variable {n s T a k d : ℕ}

def profile (n s T k d : ℕ) :=
  let m := used n s k d
  (List.range T).map fun i => k - (m/T + if i < m%T then 1 else 0)

theorem profile_eq (n s T k d : ℕ) :
    profile n s T k d = List.ofFn (beta n s T k d) := by
  apply range_map
  intro i
  rw [beta,target,load_eq]

def mark (T start q j : ℕ) :=
  (List.range q).any fun r => decide ((start+r)%T = j)

theorem mark_iff (start q : ℕ) (j : Fin T) :
    mark T start q j.val = true ↔ marked start q j := by
  simp only [mark,List.any_eq_true,List.mem_range,decide_eq_true_eq,marked]
  exact ⟨fun ⟨r,h,e⟩ => ⟨⟨r,h⟩,e⟩,fun ⟨r,e⟩ => ⟨r.val,r.isLt,e⟩⟩

def startBit (n s T k d i j : ℕ) :=
  if j = n-1 then decide ((n-1)/2 < d)
  else mark T (i*q n k d) (q n k d) (j-s)

def bit (n s T k d : ℕ) (H : Board) (i j : ℕ) :=
  if i < s then if j < s then false else startBit n s T k d i j
  else if j < s then startBit n s T k d j i
  else if i = n-1 then
    if j = n-1 then false else mark T (s*q n k d) (e n s d) (j-s)
  else if j = n-1 then mark T (s*q n k d) (e n s d) (i-s)
  else read H (i-s) (j-s)

def attach (n s T k d : ℕ) (H : Board) := make n (bit n s T k d H)

def middle (s T : ℕ) (G : Board) := make T fun i j => read G (s+i) (s+j)

variable (p : Params n s T a k d)

theorem middle_eq (G : SimpleGraph (Fin n)) :
    middle s T (board G) = board (G.comap p.middle) := by
  apply make_eq
  intro i j
  exact read_board G (p.middle i) (p.middle j)

private theorem bit_iff (H : SimpleGraph (Fin T)) (i j : Labels s T) :
    bit n s T k d (board H) (p.labels i).val (p.labels j).val = true ↔
      adjacent n s k d H i j := by
  have left (i : Fin s) : (p.labels (.inl (.inl i))).val = i.val := rfl
  have right (i : Fin T) : (p.labels (.inl (.inr i))).val = s+i.val := rfl
  have last (i : Fin 1) : (p.labels (.inr i)).val = n-1 := by
    rw [Subsingleton.elim i 0]
    exact p.last_val
  have size := p.size
  have early (i : Fin T) : s+i.val ≠ n-1 := by omega
  have finish : ¬ n-1 < s := by omega
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [left,right,last,bit,startBit,early,finish,adjacent,mark_iff,read_board]

theorem attach_eq (H : SimpleGraph (Fin T)) :
    attach n s T k d (board H) = board (p.graph H) := by
  apply make_eq
  intro i j
  obtain ⟨i,rfl⟩ := p.labels.surjective i
  obtain ⟨j,rfl⟩ := p.labels.surjective j
  rw [Bool.eq_iff_iff,decide_eq_true_eq,p.graph_adj]
  exact bit_iff p H i j

end GraphCounting.Wilf.Degrees.Layout.Machine
