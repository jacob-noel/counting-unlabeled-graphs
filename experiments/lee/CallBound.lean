import SelectionRealized

/-! # Bounding the number of placement calls

Each piece costs a recursive visit and a transporter request. Every
representative is charged for a whole pass through the pieces, even
when its word loses the final comparison.
-/

namespace Placement

open GraphIso GraphIso.Luks

variable {n c fuel : ℕ} {gs : GensData} {pts : List ℕ}

private def passBudget (c : ℕ) (bs : List (List ℕ)) :=
  (bs.map fun b => 1 + luksBound 6 c b.length).sum

/-- One branch may have unequal parts. With several branches the
primitive quotient bound pays for the repetitions of equal-sized parts. -/
private theorem cut_budget {p : Pieces} (h : Sound n gs pts p) (s : Small n c p) :
    1 + p.reps.length * (1 + passBudget c p.parts) ≤ luksBound 6 c pts.length := by
  have part := h.partition
  rcases s.sizes with one | sizes
  · rw [one, one_mul, ← Nat.add_assoc, ← part.sum]
    exact luks_seq_arith (Q := 6) (P := 2) (E := 1) (by decide) (by decide)
      part.many part.pos (fun _ _ => le_rfl)
  · have many := part.many
    obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos (by omega : 0 < p.parts.length)
    have same (d) (hd : d ∈ p.parts) : d.length = b.length :=
      Nat.eq_of_mul_eq_mul_right (by omega) ((sizes d hd).trans (sizes b hb).symm)
    have total : p.parts.length * b.length = pts.length := by
      rw [Nat.mul_comm, sizes b hb, List.length_flatten, part.sum]
    have cost : passBudget c p.parts = p.parts.length * (1 + luksBound 6 c b.length) := by
      unfold passBudget
      rw [List.map_congr_left (g := fun _ => 1 + luksBound 6 c b.length)
        (fun d hd => by rw [same d hd]), sum_map_const]
    rw [cost, ← total]
    exact luks_block_arith (Q := 6) (P := 1) (E := 1) (E' := 1) (by decide) le_rfl
      s.branches (List.length_pos_of_ne_nil h.nonempty) many (part.pos b hb)

private def CallsAt (n c fuel : ℕ) : Prop :=
  ∀ {gs : GensData} {pts : List ℕ}, Input n gs pts → gs.length ≤ n*n →
    PrimBounded (gs.denote n) c → pts.length ≤ fuel → ∀ x,
      (visit n fuel gs pts x).calls ≤ luksBound 6 c pts.length

private theorem pass_calls
    (ih : CallsAt n c fuel) {bs : List (List ℕ)}
    (parts : ∀ b ∈ bs, Input n gs b) (room : ∀ b ∈ bs, b.length ≤ fuel)
    (short : gs.length ≤ n*n) (prim : PrimBounded (gs.denote n) c) (x : StrData) :
    (pass n (visit n fuel) bs gs x).calls ≤ passBudget c bs := by
  induction bs generalizing gs x with
  | nil => simp [pass, passBudget]
  | cons b bs next =>
    have i := parts b List.mem_cons_self
    have len := room b List.mem_cons_self
    have first := ih i short prim len x
    have moved := (visit_realizes len x i).move i
    have tail := next
      (fun d hd => (parts d (List.mem_cons_of_mem b hd)).restrict moved.good moved.sub)
      (fun d hd => room d (List.mem_cons_of_mem b hd)) moved.short
      (fun H sub => prim H (sub.trans moved.sub)) (x.comp (transport n gs b (visit n fuel gs b x).word x).1)
    simpa only [pass,passBudget,List.map_cons,List.sum_cons] using
      Nat.add_le_add (Nat.add_le_add_left first 1) tail

private theorem combine_calls (ih : CallsAt n c fuel)
    {p : Pieces} (sound : Sound n gs pts p) (small : Small n c p)
    (prim : PrimBounded (gs.denote n) c) (room : pts.length ≤ fuel+1) (x : StrData) :
    (combine n (visit n fuel) p pts x).calls ≤ luksBound 6 c pts.length := by
  have bound (r : PermData) : (branch n (visit n fuel) p x r).calls ≤ passBudget c p.parts :=
    pass_calls ih sound.inputs (fun b hb => by have := sound.partition.shorter hb; omega)
      small.gens (fun H sub => prim H (sub.trans sound.sub)) (x.comp r)
  apply le_trans _ (cut_budget sound small)
  simp only [combine,List.map_map]
  apply Nat.add_le_add_left
  rw [← sum_map_const]
  exact Solver.sum_map_le_sum_map _ _ _ fun r _ => Nat.add_le_add_left (bound r) 1

private theorem one_call (c m : ℕ) : 1 ≤ luksBound 6 c m := by
  by_cases h : m = 0
  · simp [luksBound,h]
  exact le_luksBound_of_le h (by decide)

/-- The number of visits, branch charges and calls to string isomorphism
is polynomial in the initial window size for each primitive bound. -/
theorem visit_calls (i : Input n gs pts) (short : gs.length ≤ n*n)
    (prim : PrimBounded (gs.denote n) c) (room : pts.length ≤ fuel) (x : StrData) :
    (visit n fuel gs pts x).calls ≤ luksBound 6 c pts.length := by
  induction fuel generalizing gs pts x with
  | zero => exact one_call _ _
  | succ fuel ih =>
    simp only [visit]
    split
    · exact one_call _ _
    · have big : 2 ≤ pts.length := by omega
      exact combine_calls (fun {_ _} => ih) (cut_sound i big) (cut_small i big short prim)
        prim room x

end Placement

#print axioms Placement.visit_calls
