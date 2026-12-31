module

public import GraphCounting.Wilf.DegreeGridReader
public import GraphCounting.Wilf.DegreePatternStage

/-! # From grid residues to signed copies

The two splits in Table 11.1 have the same alphabet. At a valid
node one compares the incoming residue with the sum of the h
outgoing residues. The same calculation includes the last level,
where the outgoing edges carry complete words.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open LocalDivision LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def localScore (n : ℕ) (z : ℤ) (i : ℕ) : ℤ :=
  if i < z.natAbs / n.factorial then z.sign else 0

def splitScore (n q : ℕ) (edge : List ℕ → ℕ) (u : List ℕ) (i : ℕ) :=
  localScore n (delta id edge q u) i

variable {X : Type} {src : X ↪ List Bool} {n i q : X → ℕ} {z : X → ℤ}
    {edge : X → List ℕ → ℕ} {u : X → List ℕ}

theorem localScore_time (hn : ComputableInPolyTime n src encUnary)
    (hz : ComputableInPolyTime z src encIntBin) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => localScore (n x) (z x) (i x)) src encIntBin := by
  have count := binary_div' (intBin_natAbs.comp hz) (binary_factorial.comp hn)
  exact ite_decide (binary_lt' (unary_to_binary.comp hi) count) (intBin_sign.comp hz) (const 0)

theorem splitScore_time (hn : ComputableInPolyTime n src encUnary)
    (hq : ComputableInPolyTime q src encUnary)
    (he : ComputableInPolyTime (fun y : X × List ℕ => edge y.1 y.2)
      (encProd src (encList encUnary)) encNat)
    (hu : ComputableInPolyTime u src (encList encUnary)) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => splitScore (n x) (q x) (edge x) (u x) (i x)) src encIntBin :=
  localScore_time hn (delta_poly (project := fun _ : X => @id ℕ) (f := edge)
    (snd src encNat) id' he hq hu) hi

theorem localScore_eq {n : ℕ} (G : Network) (v : G.Node) (width : G.L = n.factorial)
    (i : ℕ) : localScore n (G.excess v) i =
      if i < (G.carry v).natAbs then (G.carry v).sign else 0 := by
  rw [localScore,← G.mul_carry,width,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos n),Int.sign_mul,
    Int.sign_eq_one_of_pos (Int.natCast_pos.mpr (Nat.factorial_pos n)),one_mul]

private def residues (q : ℕ) [NeZero q] : ZMod q ≃ Fin q :=
  Equiv.ofBijective (fun j => ⟨j.val,ZMod.val_lt j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => ZMod.val_injective _ (congrArg Fin.val e),
        (ZMod.card q).trans (Fintype.card_fin q).symm⟩)

theorem splitScore_eq_at {n q : ℕ} [NeZero q] (f : List ℕ → ℕ) (F : List (ZMod q) → ℤ)
    (u : List (ZMod q)) (i : ℕ)
    (ok : ∀ v, v.length ≤ u.length + 1 → (f (v.map ZMod.val) : ℤ) = F v) :
    splitScore n q f (u.map ZMod.val) i =
      localScore n (F u - ∑ j, F (u ++ [j])) i :=
  congrArg (fun z => localScore n z i)
    (delta_eq (project := id) (residues q) u f F ok)

theorem splitScore_eq {n q : ℕ} [NeZero q] (f : List ℕ → ℕ) (F : List (ZMod q) → ℤ)
    (ok : ∀ u, (f (u.map ZMod.val) : ℤ) = F u) (u : List (ZMod q)) (i : ℕ) :
    splitScore n q f (u.map ZMod.val) i =
      localScore n (F u - ∑ j, F (u ++ [j])) i :=
  splitScore_eq_at f F u i (fun v _ => ok v)

end GraphCounting.Wilf.Degrees.Reserve.Machine
