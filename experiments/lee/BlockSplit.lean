import Pieces

/-! # The transitive window split

Compute the block kernel on the unsorted block list. Sorting controls the
order of the recursive calls. The number of children in each left coset
equals the number of blocks, and the number of cosets equals the order
of the primitive group induced on them.
-/

namespace Placement

open GraphIso GraphIso.Luks GraphIso.Sims GraphIso.Programs

variable {n c : ℕ} {gs hs : GensData} {pts : List ℕ}

def blockGens (n : ℕ) (gs : GensData) (pts : List ℕ) : GensData :=
  (blockKernelModel ssOracle n (maxBlocks n gs pts) gs).2.1

def blockReps (n : ℕ) (gs : GensData) (pts : List ℕ) : List PermData :=
  cosetRepsModel n gs (blockGens n gs pts)

def blockPieces (n : ℕ) (gs : GensData) (pts : List ℕ) : Pieces :=
  ⟨blockGens n gs pts,blockReps n gs pts,orderedBlocks n gs pts⟩

/-- Compute the kernel via the induced action on extra block points,
then restrict to the old points and compress the generators. -/
theorem blockGens_spec (hw : (WinData.ofPoints n pts).Valid n) (vg : gs.AllValid n)
    (parts : IsBlockList (WinData.ofPoints n pts) (maxBlocks n gs pts))
    (perm : PermutesBlocks (gs.denote n) (maxBlocks n gs pts)) :
    (blockGens n gs pts).AllValid n ∧
      (blockGens n gs pts).denote n = blockKernel (gs.denote n) (maxBlocks n gs pts) ∧
      (blockGens n gs pts).length ≤ n*n := by
  let bs := maxBlocks n gs pts
  have valid : (extendGens n bs gs).AllValid (n + bs.length) :=
    GensData.allValid_extendTo hw parts perm vg
  obtain ⟨he, action, _⟩ := generateModel_spec valid
  obtain ⟨hk, kernel, _⟩ := kernelModel_spec he (valid_blockWin n bs.length)
  rw [action, extendGens, GensData.denote_extendTo hw parts perm vg] at kernel
  obtain ⟨good, generated, small⟩ := generateModel_spec (allValid_truncTo hw parts perm hk kernel)
  exact ⟨good, generated.trans (denote_truncTo hw parts perm hk kernel), small⟩

private theorem sorted_perm :
    (orderedBlocks n gs pts).Perm (maxBlocks n gs pts) := List.perm_insertionSort _ _

private theorem block_partition (hw : (WinData.ofPoints n pts).Valid n)
    (parts : IsBlockList (WinData.ofPoints n pts) (maxBlocks n gs pts))
    (many : 2 ≤ (maxBlocks n gs pts).length)
    (kernel : (blockGens n gs pts).denote n = blockKernel (gs.denote n) (maxBlocks n gs pts)) :
    Partition n (blockGens n gs pts) pts (orderedBlocks n gs pts) := by
  have perm := sorted_perm (n := n) (gs := gs) (pts := pts)
  have child := (seqInputs_of_blocks hw parts kernel.le).1
  refine ⟨many.trans perm.length_eq.ge, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b hb => List.length_pos_of_ne_nil (parts.2 _ (perm.mem_iff.mp hb))
  · intro b hb
    obtain ⟨nd,lt,_⟩ := child b (perm.mem_iff.mp hb)
    exact WinData.valid_ofPoints nd lt
  · exact fun b hb => (child b (perm.mem_iff.mp hb)).2.2
  · intro i
    change i ∈ (WinData.ofPoints n pts).1 ↔ _
    rw [← parts.1.mem_iff, List.mem_flatten]
    exact exists_congr fun b => and_congr_left' perm.mem_iff.symm
  · rw [(perm.map List.length).sum_eq, ← List.length_flatten]
    exact parts.1.length_eq

section Transitive

variable {u : ℕ} {rest : List ℕ}
    (hw : (WinData.ofPoints n (u :: rest)).Valid n) (vg : gs.AllValid n)
    (inv : IsInvariant (gs.denote n) (ptsSet n (u :: rest)))
    (big : 2 ≤ (u :: rest).length)
    (tr : ∀ j, j ∈ (u :: rest) ↔ SameOrbit (gs.denote n) u j)

include hw vg inv big tr

theorem block_sound : Sound n gs (u :: rest) (blockPieces n gs (u :: rest)) := by
  obtain ⟨parts,perm,many,_,_⟩ :=
    maxBlocks_spec hw vg inv (u := u) (rest := rest) rfl (by rintro rfl; simp at big) tr
  obtain ⟨valid,kernel,_⟩ := blockGens_spec hw vg parts perm
  have sub := kernel.le.trans (blockKernel_le _ _)
  obtain ⟨good,trans⟩ := cosetRepsModel_spec vg valid sub
  refine ⟨valid,sub,good,?_,?_,block_partition hw parts many kernel⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact trans.mem i
  · intro g hg
    obtain ⟨i,hi⟩ := trans.cover g hg
    exact ⟨_,List.get_mem _ i,hi⟩

/-- Cancel the order of the kernel in the transversal count and in
the homomorphism theorem. The two counts leave exactly the same factor. -/
theorem block_small (prim : PrimBounded (gs.denote n) c) :
    Small n c (blockPieces n gs (u :: rest)) := by
  obtain ⟨parts,perm,many,size,primitive⟩ :=
    maxBlocks_spec hw vg inv (u := u) (rest := rest) rfl (by rintro rfl; simp at big) tr
  dsimp only [WinData.ofPoints_fst] at parts perm many size primitive
  obtain ⟨valid,kernel,short⟩ := blockGens_spec hw vg parts perm
  have sub := kernel.le.trans (blockKernel_le _ _)
  have trans := (cosetRepsModel_spec vg valid sub).2
  have sorted := sorted_perm (n := n) (gs := gs) (pts := u :: rest)
  refine ⟨short,?_,Or.inr ?_⟩
  · have order := card_range_mul_card_blockKernel hw parts perm
    rw [← kernel] at order
    have index : (blockReps n gs (u :: rest)).length = Nat.card (blockHom hw parts perm).range :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos ((trans.card_eq sub).symm.trans order.symm)
    change (blockReps n gs (u :: rest)).length ≤ (orderedBlocks n gs (u :: rest)).length ^ c
    rw [index,sorted.length_eq]
    exact prim _ le_rfl _ (blockHom hw parts perm) many primitive
  · intro b hb
    change b.length * (orderedBlocks n gs (u :: rest)).length =
      (orderedBlocks n gs (u :: rest)).flatten.length
    rw [sorted.length_eq, List.length_flatten, (sorted.map List.length).sum_eq,
      ← List.length_flatten, parts.1.length_eq]
    exact size _ (sorted.mem_iff.mp hb)

/-- Different presentations yield the same kernel on the same window. -/
theorem block_same (vh : hs.AllValid n) (eq : gs.denote n = hs.denote n) :
    (blockPieces n gs (u :: rest)).gens.denote n =
      (blockPieces n hs (u :: rest)).gens.denote n := by
  have inv' := eq ▸ inv
  have tr' : ∀ j, j ∈ (u :: rest) ↔ SameOrbit (hs.denote n) u j := by rwa [← eq]
  have more : rest ≠ [] := by rintro rfl; simp at big
  obtain ⟨ps,pg,_⟩ := maxBlocks_spec hw vg inv rfl more tr
  obtain ⟨qs,qh,_⟩ := maxBlocks_spec hw vh inv' rfl more tr'
  have a := (blockGens_spec hw vg ps pg).2.1
  have b := (blockGens_spec hw vh qs qh).2.1
  have common := kernel_eq (win_of_valid hw vg inv) (win_of_valid hw vh inv') vg vh eq
  exact a.trans (common.trans b.symm)

end Transitive

end Placement

#print axioms Placement.block_sound
#print axioms Placement.block_small
#print axioms Placement.block_same
