module

public import GraphCounting.Wilf.LocalDivisionScoreTime

/-! # The unrestricted verifier of §10.3

At index m the arithmetic may be built for a dimension n depending on
m. The time bound applies on every input. The counting identity requires
the arithmetic to use the actual dimension and the identity term to have
room for all reserved positions.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

variable {K : Type} {dst : K ↪ List Bool} [Inhabited K]
  {A : ℕ → Type} [∀ m, CommRing (A m)] (C : Codec encUnary A dst)
  (d : ℕ → Data K) (project : ℕ → K → ℕ) (H : ℕ → ℕ)

/-- The type, floor index, reserved word and last acceptance bit all
have the fixed widths used in the pointwise proof. -/
def reader : Reader ℕ :=
  Floor.reader (fun m => budget m (H m))
    (fun a => signed C a.1 (d a.1) (project a.1) a.1 (H a.1) a.2)

variable {C d project H}

theorem reader_uniform (C : Codec encUnary A dst) (hd : Data.Efficient encUnary dst d)
    (hp : ComputableInPolyTime (fun a => project a.1 a.2) (encProd encUnary dst) encNat)
    (hh : ComputableInPolyTime H encUnary encUnary) :
    (reader C d project H).Uniform encUnary := by
  have m := fst encUnary encBits
  exact Floor.uniform (budget_poly id' hh)
    (signed_poly C hd hp m m (hh.comp m) (snd encUnary encBits))

private theorem freeze (b : ℕ → ℕ) (f : ℕ × List Bool → ℤ) (m k : ℕ) :
    acceptCount (Floor.reader b f).verify m k =
      acceptCount (Floor.reader (fun _ => b m) (fun a => f (m,a.2))).verify m k := by
  simp only [acceptCount, Reader.verify, Reader.paths, Reader.correction,
    Floor.reader, Floor.reserved, Floor.inverse]

theorem reader_count {m n : ℕ} {β S : Type} [Nonempty β] [Fintype β] [DecidableEq β]
    [CommRing S] {F : Factors n β (A m)} {e : β ≃ Fin (H m)}
    (same : n = m) (large : 2^16 ≤ n) (grid : H m ≤ 2*(2*n.choose 2+2*n))
    (D : Data.Realizes C m (d m) F e)
    (ρ : S →+ ZMod n.factorial) (extract : A m →+ S)
    (hp : ∀ a, project m (C.encode m a) = (ρ (extract a)).val)
    (hL : (n.factorial : A m) = 0) (palette : F.HasColors)
    (one : ρ 1 = 1) (fixed : ∀ s, extract (F.determinant s) = Membership.fixedGraphs s.val) :
    acceptCount (reader C d project H).verify m (Floor.bits m+1) = u m := by
  subst n
  rw [reader, freeze]
  have positive : 0 < m := by omega
  have room := identity_room large grid
  have eq := signed_count (project := project m) D positive ρ extract hp hL palette one fixed room
  exact eq

/-- An unconditional bit-cost certificate for the entire reader. -/
theorem reader_mem (C : Codec encUnary A dst) (hd : Data.Efficient encUnary dst d)
    (hp : ComputableInPolyTime (fun a => project a.1 a.2) (encProd encUnary dst) encNat)
    (hh : ComputableInPolyTime H encUnary encUnary) :
    (fun m => acceptCount (reader C d project H).verify m (Floor.bits m+1)) ∈ SharpP₁ := by
  have ok := reader_uniform C hd hp hh
  exact mem_SharpP_of_polyTime_length ok.verify_poly (unary_add' ok.width (const 1))

end GraphCounting.Wilf.LocalDivision.Unrestricted
