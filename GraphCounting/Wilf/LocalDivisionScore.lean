module

public import GraphCounting.Wilf.LocalDivisionParse

/-! # From a decoded prefix to a signed copy

Compute the difference of the remainders before dividing by n!.
The local division identity certifies both the copy count and the sign.
Invalid descriptions carry signed value zero.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Finset Code

variable {X K : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst) (x : X) (d : Data K)
  (project : K → ℕ)

/-- The remainders are formed on complete edge values in the ring. -/
def delta (f : List ℕ → K) (m : ℕ) (u : List ℕ) : ℤ :=
  (project (f u) : ℤ) -
    ((List.range m).map fun k => (project (f (u ++ [k])) : ℤ)).sum

variable [Inhabited K]

def excess (n h : ℕ) (b : Raw) :=
  if b.1 then
    -delta project (Data.column C x d n b.2.2.1) (n+1) b.2.2.2
  else
    delta project (Data.row C x d n h b.2.2.1) h b.2.2.2

def score (n h : ℕ) (l : List ℕ) :=
  let b := parse n l
  let a := excess C x d project n h b
  if legal n h l then
    if b.2.1 < a.natAbs / n.factorial then a.sign else 0
  else 0

def signed (n h : ℕ) (w : List Bool) :=
  score C x d project n h (Fields.read (fieldCount n) (base n h) w)

variable {C x d project} {n h : ℕ} {β S : Type}

omit [Inhabited K] in
theorem delta_eq [Fintype β] (e : β ≃ Fin h)
    (u : List β) (f : List ℕ → K) (g : List β → ℤ)
    (ok : ∀ v : List β, v.length ≤ u.length+1 → (project (f (v.map (grid e))) : ℤ) = g v) :
    delta project f h (u.map (grid e)) = g u - ∑ k, g (u ++ [k]) := by
  rw [delta, ok u (Nat.le_succ _), ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, sum_range]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro b
  simpa only [List.map_append, List.map_cons, List.map_nil, grid] using
    (ok (u ++ [b]) (by simp)).symm

variable [CommRing S] [Fintype β] [DecidableEq β] {F : Factors n β (A x)}
  {e : β ≃ Fin h} (D : Data.Realizes C x d F e) (hn : 0 < n)
  (ρ : S →+ ZMod n.factorial) (extract : A x →+ S)
  (hp : ∀ a, project (C.encode x a) = (ρ (extract a)).val)

include D hp hn

theorem excess_eq (i : ℕ) (z : Address n β) (hz : valid hn z) :
    excess C x d project n h (raw e i z) =
      F.numerator hn (fun a => (ρ (extract a)).val) z := by
  rcases z with ⟨s,u⟩ | ⟨y,w⟩
  · have le : u.length ≤ n := hz.1
    let r := fun v => ((ρ (extract ((rowWords n β).value F.cell s v))).val : ℤ)
    apply delta_eq e u _ r
    intro v hv
    dsimp only [raw]
    rw [D.row_eq s v (by omega), hp]
  · have le : w.length ≤ n-1 := hz.1
    let r := fun v => ((ρ (extract ((columnWords hn β).value F.cell y v))).val : ℤ)
    apply congrArg Neg.neg
    apply delta_eq (Equiv.refl (Fin (n+1))) w _ r
    intro v hv
    dsimp only [raw]
    rw [show grid (Equiv.refl (Fin (n+1))) = Fin.val from rfl,
      D.column_eq hn y v (by omega), hp]

variable (hL : (n.factorial : A x) = 0) (palette : F.HasColors)
  (one : ρ 1 = 1) (fixed : ∀ s, extract (F.determinant s) = Membership.fixedGraphs s.val)

include hL palette one fixed

theorem excess_mul (i : ℕ) (z : Address n β) (hz : valid hn z) :
    excess C x d project n h (raw e i z) = n.factorial * F.localCarry hn ρ extract z := by
  obtain ⟨v,rfl⟩ := (F.address_image hn hL palette z).mpr hz
  rw [excess_eq D hn ρ extract hp i _ hz, ← F.network_carry hn hL palette ρ one extract fixed]
  have mul := (F.network hn hL palette ρ one extract fixed).mul_carry v
  unfold Factors.network at mul
  erw [Stage.network_excess, F.excess_address hn hL palette _ (by simp)] at mul
  exact mul.symm

theorem score_fields (i : ℕ) (z : Address n β) (hz : valid hn z) :
    score C x d project n h (fields e i z) =
      if i < (F.localCarry hn ρ extract z).natAbs then (F.localCarry hn ρ extract z).sign
      else 0 := by
  rw [score]
  dsimp only
  rw [legal_fields e hn i z hz, ite_eq_left rfl, parse_fields,
    excess_mul D hn ρ extract hp hL palette one fixed i z hz, Int.natAbs_mul,
    Int.natAbs_natCast, Nat.mul_div_cancel_left _ (Nat.factorial_pos _),
    Int.sign_mul, Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.factorial_pos _)), one_mul]
  cases z <;> rfl

theorem signed_code (c : (F.network hn hL palette ρ one extract fixed).Copy) :
    signed C x d project n h (List.ofFn (F.code hn hL palette ρ one extract fixed e c)) =
      (F.network hn hL palette ρ one extract fixed).sign c := by
  let a := F.copyAddress hn hL palette ρ one extract fixed c
  obtain ⟨ok,lt⟩ := (F.copy_image hn hL palette ρ one extract fixed a).mp ⟨c,rfl⟩
  rw [signed, Factors.code]
  change score C x d project n h (Fields.read _ _ (List.ofFn
    (F.record hn hL palette ρ one extract fixed e c).pack)) = _
  rw [Fields.Record.read_pack]
  change score C x d project n h (fields e a.2.val a.1) = _
  rw [score_fields D hn ρ extract hp hL palette one fixed _ _ ok, ite_eq_left lt,
    F.copy_sign hn hL palette ρ one extract fixed]

theorem signed_invalid [Nonempty β] (w : Word (budget n h))
    (bad : w ∉ Set.range (F.code hn hL palette ρ one extract fixed e)) :
    signed C x d project n h (List.ofFn w) = 0 := by
  let l := Fields.read (fieldCount n) (base n h) (List.ofFn w)
  change score C x d project n h l = 0
  by_cases ok : legal n h l = true
  · obtain ⟨recode,check⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨z,hz,rawEq⟩ := checked_raw e hn (parse n l) check
    let i := (parse n l).2.1
    have fieldsEq : fields e i z = l := by
      rw [← write_raw, show raw e i z = parse n l from rawEq]
      exact of_decide_eq_true recode
    rw [← fieldsEq, score_fields D hn ρ extract hp hL palette one fixed _ _ hz]
    apply ite_eq_right
    intro lt
    let j : Fin (max (Fintype.card β) (n+1)) :=
      ⟨i,lt.trans_le (F.localCarry_bound hn ρ extract z)⟩
    obtain ⟨c,hc⟩ := (F.copy_image hn hL palette ρ one extract fixed (z,j)).mpr ⟨hz,lt⟩
    apply bad
    refine ⟨c, Eq.symm (((F.record hn hL palette ρ one extract fixed e c).pack_read w).mp ?_)⟩
    change l = fields e (F.copyAddress hn hL palette ρ one extract fixed c).2.val
      (F.copyAddress hn hL palette ρ one extract fixed c).1
    rw [hc]
    exact fieldsEq.symm
  · simp [score,ok]

theorem signed_count [Nonempty β] (fit : 2^(budget n h) ≤ Membership.A (Floor.identityShape n).val) :
    Cslib.Complexity.acceptCount
      (Floor.reader (fun _ => budget n h) (fun a => signed C x d project n h a.2)).verify
      n (Floor.bits n+1) = u n :=
  Floor.count F hn hL palette ρ one extract fixed fit
    (F.code hn hL palette ρ one extract fixed e)
    (signed_code D hn ρ extract hp hL palette one fixed)
    (signed_invalid D hn ρ extract hp hL palette one fixed)

end GraphCounting.Wilf.LocalDivision.Unrestricted
