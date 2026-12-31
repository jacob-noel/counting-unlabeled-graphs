import Selection

/-! # Each selected word is attained

The subgroup after the first child fixes that child's answer. All
subsequent transports therefore act in the previous group, and their
product realizes the result on the full ambient domain.
-/

namespace Placement

open GraphIso

variable {n fuel : ℕ} {gs hs : GensData} {pts : List ℕ} {x y z : StrData}
    {child : Visit} {bs : List (List ℕ)} {r : PermData} {p : Pieces}

theorem Input.restrict (i : Input n gs pts) (valid : hs.AllValid n)
    (sub : hs.denote n ≤ gs.denote n) : Input n hs pts :=
  ⟨i.valid,valid,fun g hg => i.inv g (sub hg)⟩

theorem Sound.inputs (h : Sound n gs pts p) (b) (hb : b ∈ p.parts) :
    Input n p.gens b :=
  ⟨h.partition.valid b hb,h.good,h.partition.inv b hb⟩

/-- A representative followed by an element of the subgroup is an
element of the original group. -/
theorem Realized.prepend (h : Realized n hs (x.comp r) z)
    (valid : r.Valid n) (mem : r.denote n ∈ gs.denote n)
    (sub : hs.denote n ≤ gs.denote n) : Realized n gs x z := by
  obtain ⟨s,hs,act⟩ := h.acts
  refine ⟨⟨r.denote n * s,(gs.denote n).mul_mem mem (sub hs),?_⟩,
    fun q hx => h.size q (hx.comp valid)⟩
  intro v
  rw [act,StrData.denote_comp valid]
  rfl

theorem pass_realizes (inputs : ∀ b ∈ bs, Input n gs b)
    (real : ∀ b ∈ bs, Realizes n b child) (x : StrData) :
    Realized n gs x (pass n child bs gs x).word := by
  induction bs generalizing gs x with
  | nil => exact Realized.self _ _ _
  | cons b bs ih =>
    have i := inputs b List.mem_cons_self
    have a := (real b List.mem_cons_self x i).move i
    have tail := ih (fun t ht => (inputs t (List.mem_cons_of_mem _ ht)).restrict a.good a.sub)
      (fun t ht => real t (List.mem_cons_of_mem _ ht)) (x.comp (transport n gs b (child gs b x).word x).1)
    exact tail.prepend a.valid a.mem a.sub

theorem combine_realizes (h : Sound n gs pts p)
    (real : ∀ b ∈ p.parts, Realizes n b child) (x : StrData) :
    Realized n gs x (combine n child p pts x).word := by
  obtain ⟨r,hr,eq,_⟩ := chosen h.nonempty (branch n child p x) pts
  simp only [combine,eq]
  exact (pass_realizes h.inputs real (x.comp r)).prepend (h.rep r hr) (h.mem r hr) h.sub

theorem visit_realizes (room : pts.length ≤ fuel) : Realizes n pts (visit n fuel) := by
  induction fuel generalizing pts with
  | zero => exact fun _ _ => Realized.self _ _ _
  | succ fuel ih =>
    intro gs x i
    simp only [visit]
    split
    · exact Realized.self _ _ _
    · have h := cut_sound i (by omega)
      exact combine_realizes h (fun b hb => ih (by have := h.partition.shorter hb; omega)) x

end Placement

#print axioms Placement.visit_realizes
