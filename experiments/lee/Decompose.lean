import OrbitChoice
import BlockSplit

/-! # Choose the child windows and the acting subgroup -/

namespace Placement

open GraphIso

structure Input (n : ℕ) (gs : GensData) (pts : List ℕ) : Prop where
  valid : (WinData.ofPoints n pts).Valid n
  good : gs.AllValid n
  inv : IsInvariant (gs.denote n) (ptsSet n pts)

def cut (n : ℕ) (gs : GensData) (pts : List ℕ) : Pieces :=
  let os := orbitParts n gs pts
  if 2 ≤ os.length then ⟨gs,[PermData.one n],os⟩ else blockPieces n gs pts

variable {n c : ℕ} {gs hs : GensData} {pts : List ℕ}

theorem cut_sound (i : Input n gs pts) (big : 2 ≤ pts.length) : Sound n gs pts (cut n gs pts) := by
  simp only [cut]
  split
  next many =>
    refine ⟨i.good,le_rfl,?_,?_,?_,orbit_partition i.valid i.good i.inv many⟩
    · simpa using PermData.valid_one n
    · simp
    · intro g hg
      exact ⟨_,List.mem_cons_self,by simpa using hg⟩
  next few =>
    cases pts with
    | nil => simp at big
    | cons u rest =>
      exact block_sound i.valid i.good i.inv big
        (orbitParts_transitive i.valid i.good i.inv List.mem_cons_self (by omega))

theorem cut_small (i : Input n gs pts) (big : 2 ≤ pts.length) (short : gs.length ≤ n*n)
    (prim : Luks.PrimBounded (gs.denote n) c) : Small n c (cut n gs pts) := by
  simp only [cut]
  split
  next many =>
    exact ⟨short,Nat.one_le_pow _ _ (by exact lt_of_lt_of_le (by decide : 0 < 2) many),Or.inl rfl⟩
  next few =>
    cases pts with
    | nil => simp at big
    | cons u rest =>
      exact block_small i.valid i.good i.inv big
        (orbitParts_transitive i.valid i.good i.inv List.mem_cons_self (by omega)) prim

theorem cut_same (i : Input n gs pts) (j : Input n hs pts) (big : 2 ≤ pts.length)
    (eq : gs.denote n = hs.denote n) :
    (cut n gs pts).gens.denote n = (cut n hs pts).gens.denote n ∧
    (cut n gs pts).parts = (cut n hs pts).parts := by
  simp only [cut, ← orbitParts_eq i.valid i.good i.inv j.good eq]
  split
  · exact ⟨eq,rfl⟩
  next few =>
    cases pts with
    | nil => simp at big
    | cons u rest =>
      exact ⟨block_same i.valid i.good i.inv big
        (orbitParts_transitive i.valid i.good i.inv List.mem_cons_self (by omega)) j.good eq,
        orderedBlocks_eq (Luks.win_of_valid i.valid i.good i.inv)
          (Luks.win_of_valid j.valid j.good j.inv) i.good j.good eq⟩

theorem Partition.shorter {bs} (h : Partition n gs pts bs) {b} (hb : b ∈ bs) :
    b.length < pts.length := by
  rw [← h.sum]
  have many := h.many
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hb
  have pos : 0 < ((s ++ t).map List.length).sum := by
    apply List.sum_pos
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact h.pos a (by simp at ha ⊢; tauto)
    · intro eq
      have len := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_map,List.length_nil] at len many
      omega
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at pos ⊢
  omega

theorem Sound.nonempty {p} (h : Sound n gs pts p) : p.reps ≠ [] := by
  obtain ⟨r,hr,_⟩ := h.cover 1 (gs.denote n).one_mem
  exact List.ne_nil_of_mem hr

end Placement
