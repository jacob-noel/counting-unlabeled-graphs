import Decompose
import GraphIso.Coherent.ListProg
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # Sorting the windows in the splitting program

Each list sorted by a single invocation has at most n elements. For
the outer sort the first argument of each lexicographic comparison has
length at most n as well. These bounds cover both orbits and blocks.
-/

namespace Placement.Cut

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Coherent GraphIso.Sims

def sortCost (n c : ℕ) := n * (n * (c + 12) + 10) + n + 2

def outerCost (n : ℕ) := sortCost n (14*n + 8)

def orderCost (n : ℕ) := n * (sortCost n 5 + 3) + 2 + outerCost n

variable {S : Signature} {rec : Ty × Ty} {var : Ty → Type}

/-- Sort every orbit in point order, then sort the lists lexicographically. -/
def orderProg (os : var (.list (.list .nat))) : Prog S rec var (.list (.list .nat)) :=
  .bind (mapList os (sortProg cmpNatProg)) fun parts => sortProg cmpNProg parts

theorem wf_orderProg {v w : Ty → Type} {r : Bool} {Γ : WfCtx v w}
    {x : v (.list (.list .nat))} {y : w (.list (.list .nat))}
    (mem : ⟨.list (.list .nat),x,y⟩ ∈ Γ) :
    Prog.Wf (S := S) (rec := rec) r Γ (orderProg x) (orderProg y) := by
  refine .bind (wf_mapList mem ?_) fun _ _ => wf_sortProg wfCmp_cmpN (by simp)
  intro _ _ _ _ h
  exact wf_sortProg wfCmp_cmpNat h

variable {n : ℕ} {os : List (List ℕ)}
    {a b : Ty} {X : Ctx S} {body : a.denote → Prog S (a,b) Ty.denote b}

theorem sortOuter (len : os.length ≤ n) (width : ∀ o ∈ os, o.length ≤ n) :
    RunsWithin X body (sortProg cmpNProg os) (os.insertionSort (· ≤ ·)) (outerCost n) := by
  apply RunsWithin.mono
  case h =>
    exact Coherent.RunsWithin.sortProg (ce := 14*n+8) (e := ord3) (fun _ _ => rfl)
      fun x hx y => (Coherent.RunsWithin.cmpNProg x y).mono (by have := width x hx; omega)
  case hc =>
    unfold outerCost sortCost
    gcongr

theorem order_run (len : os.length ≤ n) (width : ∀ o ∈ os, o.length ≤ n) :
    RunsWithin X body (orderProg os)
      ((os.map (List.insertionSort (· ≤ ·))).insertionSort (· ≤ ·)) (orderCost n) := by
  have pre (o : List ℕ) (ho : o ∈ os) :
      RunsWithin X body (sortProg cmpNatProg o) (o.insertionSort (· ≤ ·)) (sortCost n 5) := by
    apply RunsWithin.mono
    case h =>
      exact Coherent.RunsWithin.sortProg (ce := 5) (e := ord3) (fun _ _ => rfl)
        fun x _ y => Coherent.RunsWithin.cmpNatProg x y
    case hc =>
      have := width o ho
      unfold sortCost
      gcongr
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.mapList_le (F := List.insertionSort (· ≤ ·)) pre)
    apply sortOuter (n := n) (by simpa using len)
    intro p hp
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hp
    simpa using width o ho
  case hc =>
    unfold orderCost
    gcongr

/-- A block partition pays for the list of blocks and for each block. -/
theorem bounds {w : WinData} (valid : w.Valid n) (blocks : IsBlockList w os) :
    os.length ≤ n ∧ ∀ o ∈ os, o.length ≤ n := by
  have total := blocks.1.length_eq.le.trans (WinData.length_le valid)
  rw [List.length_flatten] at total
  exact ⟨(IsBlockList.length_le blocks).trans (WinData.length_le valid),
    fun _ ho => (le_sum_of_mem_nat (List.mem_map_of_mem ho)).trans total⟩

variable {gs : GensData} {pts : List ℕ}

theorem order_orbits (i : Input n gs pts) :
    RunsWithin X body (orderProg (orbitsModel n gs (WinData.ofPoints n pts)))
      (orbitParts n gs pts) (orderCost n) := by
  have h := orbitsModel_spec i.good i.valid i.inv
  obtain ⟨len,width⟩ := bounds i.valid ⟨h.1,fun o ho => (h.2 o ho).1⟩
  exact order_run len width

end Placement.Cut
