import StageOrder

/-! # Comparing two runs in common level coordinates

At the start of step r the graphs already agree through the prefix
of radius r. They can have different generators and different orders
in their adjacency lists. After the step it is enough to reestablish
that agreement for radius r+1 and preserve an isomorphism of the
whole graphs.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

/-- An isomorphism preserving the fixed level array. -/
structure Aligned (n : ℕ) (lev : Array ℕ) (G H : GraphData) (p : Perm (Fin n)) : Prop where
  level : ∀ u < n, get lev (act p u) = get lev u
  adj : ∀ u v, u < n → v < n → (Adj G u v ↔ Adj H (act p u) (act p v))

variable {n : ℕ} {lev : Array ℕ} {G H K : GraphData} {p q : Perm (Fin n)}

theorem Aligned.refl (n : ℕ) (lev : Array ℕ) (G : GraphData) : Aligned n lev G G 1 :=
  ⟨fun _ _ => by rw [act_one], fun _ _ _ _ => by rw [act_one,act_one]⟩

theorem Aligned.symm (h : Aligned n lev G H p) : Aligned n lev H G p⁻¹ := by
  refine ⟨lev_inv h.level,fun _ _ hu hv => ?_⟩
  have e := (h.adj _ _ (act_lt p⁻¹ hu) (act_lt p⁻¹ hv)).symm
  rwa [act_act_inv,act_act_inv] at e

theorem Aligned.trans (h : Aligned n lev G H p) (e : Aligned n lev H K q) :
    Aligned n lev G K (q*p) := by
  constructor
  · intro u hu
    rw [act_mul,e.level _ (act_lt p hu),h.level _ hu]
  · intro u v hu hv
    rw [act_mul,act_mul]
    exact (h.adj u v hu hv).trans (e.adj _ _ (act_lt p hu) (act_lt p hv))

namespace Stage

variable {s : Stage} {t : Perm (Fin s.N)} {roots roots' : List ℕ} {gs hs : GensData}

theorem restrict_aligned (h : Aligned s.N s.lev G H t) : s.Relabels G H t := by
  refine ⟨h.level,fun u v hu hv => ?_⟩
  unfold EdgeR
  rw [h.adj u v hu hv,h.level u hu,h.level v hv]

theorem Prefix.self (s : Stage) (G : GraphData) : s.Prefix G G :=
  fun _ _ _ _ => Iff.rfl

/-- The final extra step inserts the edges within the last level. -/
theorem Prefix.finish (h : s.Prefix G H) (hg : LayeredD s.Δ s.N G roots s.lev)
    (done : s.r = s.N) {u v : ℕ} (hu : u < s.N) (hv : v < s.N) :
    Adj G u v ↔ Adj H u v := by
  have a := hg.reach u hu
  have b := hg.reach v hv
  have e := h u v hu hv
  simpa only [EdgeR,done,a,b,a.le,b.le,true_or,and_true] using e

end Stage
end Placement
