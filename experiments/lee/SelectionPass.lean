import SelectionRealized

/-! # Invariance along a sequence of windows

A child fixes the word on its own part. The remaining children act
through its stabilizer, so the final word still agrees there. For
two presentations of the same group we compare the two residual
problems by conjugating the original match by the two transporters.
-/

namespace Placement

open GraphIso Equiv

variable {n : ℕ} {gs hs : GensData} {pts : List ℕ} {x y z w : StrData}
    {child : Visit} {bs : List (List ℕ)} {a d : PermData × GensData}
    {i : Input n gs pts} {j : Input n hs pts} {g : Perm (Fin n)}

theorem Moved.preserve (h : Moved i x z a) (tail : Realized n a.2 (x.comp a.1) w) :
    Set.EqOn (w.denote n) (z.denote n) (ptsSet n pts) := by
  obtain ⟨s,hs,act⟩ := tail.acts
  rw [h.group,mem_aut] at hs
  intro u hu
  rw [act,StrData.denote_comp h.valid]
  exact ((hs.2 u hu).trans (h.agrees _ (i.inv s hs.1 u hu))).symm

theorem Moved.pair (l : Moved i x z a) (r : Moved j y w d)
    (eq : gs.denote n = hs.denote n)
    (same : Set.EqOn (z.denote n) (w.denote n) (ptsSet n pts))
    (hg : g ∈ gs.denote n) (xy : Matches (ptsSet n pts) g (x.denote n) (y.denote n)) :
    a.2.denote n = d.2.denote n ∧ ∃ u ∈ a.2.denote n,
      ∀ V, IsInvariant (gs.denote n) V → Matches V g (x.denote n) (y.denote n) →
        Matches V u ((x.comp a.1).denote n) ((y.comp d.1).denote n) := by
  constructor
  · rw [l.group,r.group]
    ext t
    rw [mem_aut,mem_aut,← eq]
    exact and_congr_right fun ht => forall_congr' fun v => forall_congr' fun hv => by
      rw [same hv,same (i.inv t ht v hv)]
  let u := (d.1.denote n)⁻¹ * (g * a.1.denote n)
  have hd : d.1.denote n ∈ gs.denote n := eq.symm ▸ r.mem
  have hu : u ∈ gs.denote n :=
    (gs.denote n).mul_mem ((gs.denote n).inv_mem hd) ((gs.denote n).mul_mem hg l.mem)
  have comp (v : Fin n) : d.1.denote n (u v) = g (a.1.denote n v) := by simp [u]
  refine ⟨u,?_,?_⟩
  · rw [l.group,mem_aut]
    refine ⟨hu,fun v hv => ?_⟩
    have uv := i.inv _ hu _ hv
    rw [l.agrees _ hv,xy _ (i.inv _ l.mem _ hv),same uv,r.agrees _ uv,comp]
  · intro V inv h v hv
    simp only [StrData.denote_comp l.valid,StrData.denote_comp r.valid,comp]
    exact h _ (inv _ l.mem v hv)

theorem pass_stable (left : ∀ b ∈ bs, Input n gs b) (right : ∀ b ∈ bs, Input n hs b)
    (real : ∀ b ∈ bs, Realizes n b child) (stable : ∀ b ∈ bs, Stable n b child)
    (eq : gs.denote n = hs.denote n) (hg : g ∈ gs.denote n)
    (xy : ∀ b ∈ bs, Matches (ptsSet n b) g (x.denote n) (y.denote n)) :
    ∀ b ∈ bs, Set.EqOn ((pass n child bs gs x).word.denote n)
      ((pass n child bs hs y).word.denote n) (ptsSet n b) := by
  induction bs generalizing gs hs g x y with
  | nil => simp
  | cons b bs ih =>
    have i := left b List.mem_cons_self
    have j := right b List.mem_cons_self
    have l := (real b List.mem_cons_self x i).move i
    have r := (real b List.mem_cons_self y j).move j
    have matchB := xy b List.mem_cons_self
    have same := stable b List.mem_cons_self i j eq hg matchB
    obtain ⟨eq',u,hu,step⟩ := l.pair r eq same hg matchB
    have rest := fun t (ht : t ∈ bs) => List.mem_cons_of_mem b ht
    have left' := fun t ht => (left t (rest t ht)).restrict l.good l.sub
    have right' := fun t ht => (right t (rest t ht)).restrict r.good r.sub
    have real' (t) (ht : t ∈ bs) : Realizes n t child := real t (rest t ht)
    intro part mem
    rcases List.mem_cons.mp mem with h|h
    · subst part
      have hl := l.preserve (pass_realizes left' real' _)
      have hr := r.preserve (pass_realizes right' real' _)
      exact fun _ hv => (hl hv).trans ((same hv).trans (hr hv).symm)
    · exact ih left' right' real' (fun t ht => stable t (rest t ht)) eq' hu
        (fun t ht => step _ (left t (rest t ht)).inv (xy t (rest t ht))) _ h

end Placement
