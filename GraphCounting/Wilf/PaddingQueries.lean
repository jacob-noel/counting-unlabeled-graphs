module

public import GraphCounting.Wilf.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Unary gcd calculations on table entries and cycle lengths -/

@[expose] public section

namespace GraphCounting.Wilf.Padding

open Turing.MultiTapeTM ComputableInPolyTime

/-- A unary gcd is obtained from the binary algorithm, capped by the
sum of its inputs. This cap works even when either input vanishes. -/
theorem gcd_poly {Y : Type} {src : Y ↪ List Bool} {m n : Y → ℕ}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun y => (m y).gcd (n y)) src encUnary := by
  have value := binary_gcd' (unary_to_binary.comp hm) (unary_to_binary.comp hn)
  apply binary_to_unary_bounded value (unary_add' hm hn)
  intro y
  by_cases zero : m y = 0
  · simp [zero]
  exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero zero)).trans (Nat.le_add_right _ _)

end GraphCounting.Wilf.Padding
