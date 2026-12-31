module

public import GraphCounting.Wilf.DegreeReserveInjection
public import GraphCounting.Wilf.DegreeReflectionMachine

/-! # The degree word in a floor position

The original graph supplies the digits, in increasing vertex order.
The low T places of the address hold this word. In particular, reading
it back does not require unranking any strip.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine

def degreeCode (n T : ℕ) (G : Board) : ℕ :=
  ((List.range T).map fun i => (digits T G).getD i 0 * n^i).sum

/-- Use a positive final divisor even at the unused base zero. -/
def degreeWord (n T z : ℕ) : List ℕ :=
  (List.range T).map fun i => z % n^T / n^i % max n 1

variable {n s T a k d m : ℕ} {S : Finset ℕ}

theorem degreeCode_cast (hn : T ≤ n) (G : SimpleGraph (Fin T)) :
    degreeCode n T (board G) =
      (finFunctionFinEquiv (fun i => Fin.castLE hn (Reflection.digits G i))).val := by
  rw [degreeCode, digits_eq, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  rfl

theorem degreeWord_eq (hn : 0 < n) (T z : ℕ) :
    degreeWord n T z = List.ofFn fun i : Fin T =>
      (finFunctionFinEquiv.symm ⟨z % n^T, Nat.mod_lt _ (Nat.pow_pos hn)⟩ i : Fin n).val := by
  unfold degreeWord
  rw [max_eq_left hn]
  exact range_map fun _ => rfl

theorem degreeWord_residue (hn : 0 < n) (z : ℕ) (w : Fin T → Fin n)
    (hz : z % n^T = (finFunctionFinEquiv w).val) :
    degreeWord n T z = List.ofFn fun i => (w i).val := by
  rw [degreeWord_eq hn]
  have same : (⟨z % n^T, Nat.mod_lt _ (Nat.pow_pos hn)⟩ : Fin (n^T)) =
      finFunctionFinEquiv w := Fin.ext hz
  rw [same,Equiv.symm_apply_apply]

theorem degreeWord_code (hn : T ≤ n) (G : SimpleGraph (Fin T)) :
    degreeWord n T (degreeCode n T (board G)) = List.ofFn (Reflection.degrees G) := by
  by_cases pos : 0 < n
  · rw [degreeCode_cast hn]
    exact degreeWord_residue pos _ (fun i => Fin.castLE hn (Reflection.digits G i))
      (Nat.mod_eq_of_lt (Fin.isLt _))
  · obtain rfl : T = 0 := by omega
    simp [degreeWord]

variable (p : Layout.Params n s T a k d)

theorem degreeCode_eq (size : ∑ i, Layout.beta n s T k d i = 2*m) (g : Reflection.FixedSize T m) :
    degreeCode n T (board g.val) = (finFunctionFinEquiv (message p size g).2).val :=
  degreeCode_cast (by have := p.size; omega) g.val

theorem degreeWord_position (hk : k ∈ S) (hd : d ∈ S)
    (capacity : n.factorial * n^T ≤ a.factorial ^ (s/a * (k/2)))
    (size : ∑ i, Layout.beta n s T k d i = 2*m) (g : Reflection.FixedSize T m) :
    let w := message p size g
    let f := p.passes hk hd w.1
    let z := position (ranks p S _) f (p.enough w.1.val)
      (by rw [p.initial_card]; exact capacity) w.2
    degreeWord n T z.val = List.ofFn (Reflection.degrees g.val) := by
  intro w f z
  exact degreeWord_residue (by have := p.size; omega) z.val w.2
    (mod_position _ _ _ _ _)

end GraphCounting.Wilf.Degrees.Reserve.Machine
