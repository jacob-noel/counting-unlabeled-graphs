import CutProgSort

/-! # Programs for the two splitting rules

The transitive branch computes the kernel and its transversal before
sorting the blocks. Only the point order passed to the subcalls needs
normalization. In the other branch there is just one representative.
-/

namespace Placement.Cut

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Coherent GraphIso.Sims GraphIso.Luks

abbrev outputTy := Ty.prod Ty.gens (.prod Ty.gens (.list (.list .nat)))

def output (p : Pieces) : outputTy.denote := (p.gens,p.reps,p.parts)

variable {rec : Ty × Ty} {var : Ty → Type}

def orbitProg (n : var .nat) (gs : var Ty.gens) (os : var (.list (.list .nat))) :
    Prog (groupSig .unit) rec var outputTy :=
  .bind (permOne n) fun id =>
  .bind (.op0 .nil) fun empty =>
  .bind (.op2 .cons id empty) fun rs =>
  .bind (.op2 .pair rs os) fun rest =>
  .op2 .pair gs rest

def transitiveProg (n : var .nat) (gs : var Ty.gens) (pts : var (.list .nat))
    (G : var (Ty.group .unit)) : Prog (groupSig .unit) rec var outputTy :=
  .bind (maxBlocksProg n gs pts) fun bs =>
  .bind (blockKernelProg n gs bs) fun K =>
  .bind (.op2 .pair G K) fun groups =>
  .bind (Prog.call (S := groupSig .unit) GroupOp.cosetReps groups) fun rs =>
  .bind (.op1 .snd K) fun kd =>
  .bind (.op1 .fst kd) fun ks =>
  .bind (sortProg cmpNProg bs) fun parts =>
  .bind (.op2 .pair rs parts) fun rest =>
  .op2 .pair ks rest

section Wf

variable {v w : Ty → Type} {r : Bool} {Γ : WfCtx v w}
    {n₁ : v .nat} {n₂ : w .nat} {g₁ : v Ty.gens} {g₂ : w Ty.gens}

theorem wf_orbitProg {o₁ : v (.list (.list .nat))} {o₂ : w (.list (.list .nat))}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (ho : ⟨.list (.list .nat),o₁,o₂⟩ ∈ Γ) :
    Prog.Wf (rec := rec) r Γ (orbitProg n₁ g₁ o₁) (orbitProg n₂ g₂ o₂) := by
  refine .bind (wf_permOne hn) fun _ _ => ?_
  prog_wf

theorem wf_transitiveProg {p₁ : v (.list .nat)} {p₂ : w (.list .nat)}
    {G₁ : v (Ty.group .unit)} {G₂ : w (Ty.group .unit)}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) (hG : ⟨Ty.group .unit,G₁,G₂⟩ ∈ Γ) :
    Prog.Wf (rec := rec) r Γ (transitiveProg n₁ g₁ p₁ G₁) (transitiveProg n₂ g₂ p₂ G₂) := by
  refine .bind (wf_maxBlocksProg hn hg hp) fun _ _ =>
    .bind (wf_blockKernelProg (by simp [hn]) (by simp [hg]) (by simp)) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hG]) (.cons (by simp) .nil))) fun _ _ =>
    .bind (.call _ List.mem_cons_self) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (.prim _ (.cons (by simp) .nil)) fun _ _ =>
    .bind (wf_sortProg wfCmp_cmpN (by simp)) fun _ _ => ?_
  prog_wf

end Wf

variable {a b : Ty} {body : a.denote → Prog (groupSig .unit) (a,b) Ty.denote b}
    {n c : ℕ} {gs : GensData}

theorem orbit_run (n : ℕ) (gs : GensData) (os : List (List ℕ)) :
    RunsWithin ssCtx body (orbitProg n gs os) (gs,[PermData.one n],os) (2*n+7) := by
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.permOne n)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

def branchCost {G : Subgroup (Equiv.Perm (Fin n))}
    (B : LuksBounds ssCtx ssDV n (n*n) (n^c) G) :=
  maxBlocksCost n n (n*n) + blockKernelCost n n n (n*n) B.sKe B.Bge B.Bke B.Bgt +
    B.Bcr + outerCost n + 5

theorem transitive_run {u : ℕ} {rest : List ℕ}
    (B : LuksBounds ssCtx ssDV n (n*n) (n^c) (gs.denote n))
    (i : Input n gs (u :: rest)) (big : 2 ≤ (u :: rest).length) (short : gs.length ≤ n*n)
    (prim : PrimBounded (gs.denote n) c)
    (tr : ∀ j, j ∈ u :: rest ↔ SameOrbit (gs.denote n) u j) :
    RunsWithin ssCtx body (transitiveProg n gs (u :: rest) (n,gs,()))
      (output (blockPieces n gs (u :: rest))) (branchCost B) := by
  let w := WinData.ofPoints n (u :: rest)
  let bs := maxBlocks n gs (u :: rest)
  let K := blockKernelModel ssOracle n bs gs
  have good : GroupValid (D := .unit) ssDV n gs () := ⟨i.good,trivial⟩
  obtain ⟨parts,perm,_,_,_⟩ := maxBlocks_spec i.valid i.good i.inv
    (u := u) (rest := rest) rfl (by rintro rfl; simp at big) tr
  have len : (u :: rest).length ≤ n := WinData.length_le i.valid
  obtain ⟨count,width⟩ := bounds i.valid parts
  obtain ⟨ge,ke,gt,small,_⟩ := B.blocks gs () w bs short le_rfl good i.valid parts perm
  obtain ⟨kernel,_,_,_⟩ := RunsWithin.blockKernelProg (X := ssCtx) (body := body)
    (DV := ssDV) (fun op x _ h => ssOracle_meets op x h) (fun _ _ _ h => h)
    i.valid parts perm i.good ge ke gt
  have costK := blockKernelCost_mono (Bge := B.Bge) (Bke := B.Bke) (Bgt := B.Bgt)
    (n := n) (parts.1.length_eq.le.trans len) count short small
  obtain ⟨valid,den,_⟩ := blockGens_spec i.valid i.good parts perm
  have pre : ssCtx.Pre GroupOp.cosetReps ((n,gs,()),K) :=
    ⟨good,⟨valid,trivial⟩,rfl,den.le.trans (blockKernel_le _ _)⟩
  have smallR := (block_small i.valid i.good i.inv big tr prim).branches
  have bound : (blockReps n gs (u :: rest)).length ≤ n^c := by
    apply smallR.trans
    apply Nat.pow_le_pow_left
    simpa [blockPieces,orderedBlocks] using count
  have reps := B.cosetReps gs () w bs short le_rfl good i.valid parts perm bound
  apply RunsWithin.mono
  case h =>
    run_step ((RunsWithin.maxBlocksProg (win_of_valid i.valid i.good i.inv)).mono
      (maxBlocksCost_mono len short))
    run_step (kernel.mono costK)
    run_step (RunsWithin.prim _ _)
    run_step ((RunsWithin.call (X := ssCtx) pre).mono reps)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (sortOuter count width)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost,branchCost]; omega

end Placement.Cut
