import WordBound

/-! # A single output for the canonical word and its labeling coset

The word retains the full input alphabet. The second field records a
transporter and a short generating list for the canonical stabilizer.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.TM

def labelData (n : ℕ) (gs : GensData) (pts : List ℕ) (x : StrData) :
    (Ty.prod Ty.str (Ty.answer Ty.unit)).denote :=
  let z := (selectWindow n gs pts x).word
  (z,solve n gs (WinData.ofPoints n pts) z x)

variable {n : ℕ} {gs : GensData} {pts : List ℕ} {x : StrData}

/-- A selected word is always attained. The second field therefore
contains the very same transporter and generators as `label`. -/
theorem labelData_spec (i : Input n gs pts) (x : StrData) :
    let (t,H) := label n gs pts x
    labelData n gs pts x = ((selectWindow n gs pts x).word,some (t,n,H,())) := by
  have moved := label_spec i x
  have found := transport_answer i.valid i.good i.inv
    (c := (selectWindow n gs pts x).word) (x := x)
    ⟨_,moved.mem,moved.agrees⟩
  exact congrArg (fun a => ((selectWindow n gs pts x).word,a)) found

theorem coset_bound (i : Input n gs pts) (z x : StrData) :
    (ser (Ty.answer Ty.unit) (solve n gs (WinData.ofPoints n pts) z x)).length ≤
      8*(n+1)^4 := by
  obtain ⟨_,run⟩ := solve_runs z x i.valid i.good i.inv
  obtain ⟨_,_,exec,_,ok,short⟩ := solve_short (z,x) Groups.boundedSections_card
    i.valid (PermData.valid_one n) i.good i.inv
  rw [(run.unique exec).1]
  exact answer_bound ok short

theorem label_bound (i : Input n gs pts) (hx : x.size = n) :
    let L := (ser Solver.Ty.input (request n gs (WinData.ofPoints n pts) x x)).length
    (ser (Ty.prod Ty.str (Ty.answer Ty.unit)) (labelData n gs pts x)).length ≤
      L + 8*(L+1)^4 := by
  have domain := (input_bounds (xy := (x,x)) (σd := PermData.one n) (gs := gs) i.valid).1
  change (ser Ty.str (selectWindow n gs pts x).word ++
    ser (Ty.answer Ty.unit) (solve n gs (WinData.ofPoints n pts)
      (selectWindow n gs pts x).word x)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (select_bound i hx)
    ((coset_bound i _ x).trans (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_left (Nat.add_le_add_right domain 1) 4)))

end Placement

#print axioms Placement.labelData_spec
#print axioms Placement.label_bound
