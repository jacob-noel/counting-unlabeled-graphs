import GraphIso.Solver.LuksBounded
import BlockChoice

/-! # Common interface for orbits and blocks

In the orbit case the subgroup is the whole group and one branch
suffices. In the transitive case we pass to the kernel of the block
action and run through a left cover.
-/

namespace Placement

open GraphIso GraphIso.Luks

structure Pieces where
  gens : GensData
  reps : List PermData
  parts : List (List ℕ)

structure Partition (n : ℕ) (gs : GensData) (pts : List ℕ) (os : List (List ℕ)) : Prop where
  many : 2 ≤ os.length
  pos : ∀ b ∈ os, 0 < b.length
  valid : ∀ b ∈ os, (WinData.ofPoints n b).Valid n
  inv : ∀ b ∈ os, IsInvariant (gs.denote n) (ptsSet n b)
  union : ∀ i, i ∈ pts ↔ ∃ b ∈ os, i ∈ b
  sum : (os.map List.length).sum = pts.length

structure Sound (n : ℕ) (gs : GensData) (pts : List ℕ) (p : Pieces) : Prop where
  good : p.gens.AllValid n
  sub : p.gens.denote n ≤ gs.denote n
  rep : ∀ r ∈ p.reps, PermData.Valid n r
  mem : ∀ r ∈ p.reps, PermData.denote n r ∈ gs.denote n
  cover : ∀ g ∈ gs.denote n, ∃ r ∈ p.reps, (PermData.denote n r)⁻¹ * g ∈ p.gens.denote n
  partition : Partition n p.gens pts p.parts

structure Small (n c : ℕ) (p : Pieces) : Prop where
  gens : p.gens.length ≤ n*n
  branches : p.reps.length ≤ p.parts.length ^ c
  sizes : p.reps.length = 1 ∨ ∀ b ∈ p.parts, b.length * p.parts.length = p.parts.flatten.length

end Placement
