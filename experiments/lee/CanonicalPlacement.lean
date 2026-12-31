import GraphIso.Semantics.StringIso

/-! # Recovering the labeling coset from a canonical string

A canonical placement chooses a word on an invariant window.
String isomorphism recovers all permutations realizing that choice.
-/

namespace Placement

open GraphIso Equiv

variable {Ω α : Type} {G : Subgroup (Perm Ω)} {W : Set Ω} {x : Ω → α}

/-- The canonical string is specified only on W. Its extension to the
remaining positions has no mathematical significance. -/
structure Canonical (G : Subgroup (Perm Ω)) (W : Set Ω) (α : Type) where
  pick : (Ω → α) → Ω → α
  realized : ∀ x, ∃ t ∈ G, Matches W t (pick x) x
  stable : ∀ {x y g}, g ∈ G → Matches W g x y → Set.EqOn (pick x) (pick y) W

/-- Send the chosen word to the original input. Lee's solver gives the
full stabilizer on the canonical side, in the right orientation for
the next window. -/
theorem recover (F : Canonical G W α) (hW : IsInvariant G W) {a : Answer Ω}
    {c : Ω → α} (chosen : Set.EqOn c (F.pick x) W) (ok : Answer.IsCorrect a W 1 G c x) :
    ∃ t ∈ G, Matches W t c x ∧ a = some (t, aut hW c) := by
  obtain ⟨p,hp,matchP⟩ := F.realized x
  have mem : p ∈ iso W 1 G c x := mem_iso.mpr
    ⟨by simpa using hp,fun v hv => (chosen hv).trans (matchP v hv)⟩
  rcases a with _ | ⟨t,H⟩
  · rw [ok.eq_none_iff.mp rfl] at mem
    exact (Set.notMem_empty _ mem).elim
  · obtain ⟨sol,rfl⟩ := Answer.IsCorrect.of_some hW ok
    obtain ⟨ht,matchT⟩ := mem_iso.mp sol
    exact ⟨t,by simpa using ht,matchT,rfl⟩

end Placement
