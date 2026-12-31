import GraphIso.TM.Main
import GraphIso.Solver.Luks

/-! # Serialized sizes for Luks's string solver

The input pays for the window mask and for one tag per generator.
The output, when present, consists of the transporter, the degree,
and a bounded list of generators represented by permutation tables.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Sims GraphIso.TM

theorem serialized_tags (t : Ty) (xs : List t.denote) :
    xs.length ≤ (serElems t xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [serElems_cons,List.length_cons,List.length_cons,List.length_append]
    exact Nat.succ_le_succ (ih.trans (Nat.le_add_left _ _))

theorem input_bounds {n : ℕ} {xy : StrData × StrData} {w : WinData} {σd : PermData}
    {gs : GensData} (hw : w.Valid n) :
    n ≤ (ser Solver.Ty.input (xy,w,σd,n,gs)).length ∧
      gs.length ≤ (ser Solver.Ty.input (xy,w,σd,n,gs)).length := by
  have mask := serialized_tags .bool w.2.toList.reverse
  rw [List.length_reverse,Array.length_toList,hw.size_mask] at mask
  have generators := serialized_tags Ty.perm gs
  have prod (a b : Ty) (x : a.denote) (y : b.denote) :
      (ser (.prod a b) (x,y)).length = (ser a x).length + (ser b y).length :=
    List.length_append
  rcases w with ⟨pts,bits⟩
  simp only [Solver.Ty.input,Ty.win,Ty.gens,prod,ser_array,ser_list,List.length_append]
  dsimp only at mask
  omega

private theorem payload (t : Ty) (xs : List t.denote) (B : ℕ)
    (ok : ∀ x ∈ xs, (ser t x).length ≤ B) :
    (serElems t xs).length ≤ xs.length * (B+1) := by
  induction xs with
  | nil => simp [serElems]
  | cons x xs ih =>
    have first := ok x List.mem_cons_self
    have rest := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    rw [serElems_cons,List.length_cons,List.length_cons,List.length_append,Nat.succ_mul]
    omega

private theorem number (n : ℕ) : (ser .nat n).length ≤ n+1 := by
  change (bits (toBits n) ++ [Sym.nd]).length ≤ _
  rw [List.length_append,length_bits,List.length_singleton]
  exact Nat.succ_le_succ (length_toBits_le n)

private theorem table {n : ℕ} (v : Array ℕ) (size : v.size = n)
    (lt : ∀ i < n, GraphIso.get v i < n) :
    (ser (.array .nat) v).length ≤ n*(n+1)+1 := by
  rw [ser_array,List.length_append,List.length_singleton]
  apply Nat.succ_le_succ
  have bound (x : ℕ) (hx : x ∈ v.toList.reverse) : (ser .nat x).length ≤ n := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hx)
    apply (number _).trans
    have h : i < v.size := by simpa using hi
    simpa [GraphIso.get,Array.getD,h] using lt i (h.trans_eq size)
  simpa only [List.length_reverse,Array.length_toList,size] using
    payload .nat v.toList.reverse n bound

private theorem permutation {n : ℕ} {d : PermData} (h : d.Valid n) :
    (ser Ty.perm d).length ≤ 2*(n*(n+1)+1) := by
  change (ser (.array .nat) d.1 ++ ser (.array .nat) d.2).length ≤ _
  rw [List.length_append,two_mul]
  exact Nat.add_le_add (table _ h.size_fwd h.fwd_lt) (table _ h.size_inv h.inv_lt)

theorem answer_bound {n : ℕ} {W : Set (Fin n)} {σ : Equiv.Perm (Fin n)}
    {G : Subgroup (Equiv.Perm (Fin n))} {x y : Fin n → ℕ} {ans : AnswerData Ty.unit}
    (ok : AnsOK ssDV n W σ G x y ans)
    (small : ∀ c : CosetData Ty.unit, ans = some c → c.2.gens.length ≤ n*n) :
    (ser (Ty.answer Ty.unit) ans).length ≤ 8*(n+1)^4 := by
  rcases ans with _ | ⟨τ,k,gs,_⟩
  · change 1 ≤ 8*(n+1)^4
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨ht,degree,⟨hv,_⟩,_⟩ := ok
  change k = n at degree
  subst k
  have count : gs.length ≤ n*n := small _ rfl
  have gen := (payload Ty.perm gs (2*(n*(n+1)+1))
    (fun d hd => permutation (hv d hd))).trans (Nat.mul_le_mul_right _ count)
  have rep := permutation ht
  have num := number n
  change (Sym.tag .some :: (ser Ty.perm τ ++ (ser .nat n ++
    (serElems Ty.perm gs ++ [Sym.tag .nil] ++ [])))).length ≤ _
  simp only [List.length_cons,List.length_append,List.length_nil]
  ring_nf at gen rep ⊢
  omega

end Placement

#print axioms Placement.input_bounds
#print axioms Placement.answer_bound
