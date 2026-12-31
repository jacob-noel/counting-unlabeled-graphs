import StageOrder

/-! # Relabeling a graph in the chosen coordinates

The forward array says which input vertex occupies each new position.
A row is read once at that vertex. Its entries are translated back by
the inverse array, retaining their list order.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims

def relabel (G : GraphData) (p : PermData) : GraphData :=
  amap (fun u => (nbrs G u).map (get p.2)) p.1

variable {Δ N : ℕ} {G : GraphData} {p : PermData} {roots : List ℕ} {lev : Array ℕ}

theorem relabel_size (G : GraphData) (hp : p.Valid N) : (relabel G p).size = N := by
  rw [relabel,size_amap,hp.size_fwd]

theorem relabel_row (G : GraphData) (hp : p.Valid N) {u : ℕ} (hu : u < N) :
    nbrs (relabel G p) u = (nbrs G (get p.1 u)).map (get p.2) := by
  have lt : u < p.1.size := hp.size_fwd.symm ▸ hu
  simp [relabel,nbrs,Array.getD_eq_getD_getElem?,lt,get_eq_getElem lt]

theorem relabel_adj (valid : G.ValidD Δ N) (hp : p.Valid N) {u v : ℕ} (hu : u < N) (hv : v < N) :
    Adj (relabel G p) u v ↔ Adj G (act (p.denote N) u) (act (p.denote N) v) := by
  rw [← get_fst_of_valid hp hu,← get_fst_of_valid hp hv,Adj,relabel_row G hp hu,List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [hp.fwd_inv _ (valid.lt _ _ hw)]
    exact hw
  · intro h
    exact ⟨_,h,hp.inv_fwd v hv⟩

private theorem bounds (valid : G.ValidD Δ N) (hp : p.Valid N) {u v : ℕ}
    (h : Adj (relabel G p) u v) : u < N ∧ v < N := by
  have hu : u < N := by
    by_contra! ge
    have empty := nbrs_of_ge (G := relabel G p) ((relabel_size G hp).le.trans ge)
    rw [Adj,empty] at h
    exact List.not_mem_nil h
  rw [Adj,relabel_row G hp hu] at h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact ⟨hu,hp.inv_lt w (valid.lt _ _ hw)⟩

theorem relabel_nbrs (valid : G.ValidD Δ N) (hp : p.Valid N) (u : ℕ) :
    nbrs (relabel G p) u =
      (nbrs G (act (p.denote N) u)).map (act (p.denote N)⁻¹) := by
  rcases Nat.lt_or_ge u N with hu | ge
  · rw [relabel_row G hp hu,← get_fst_of_valid hp hu]
    apply List.map_congr_left
    exact fun _ h => get_snd_of_valid hp (valid.lt _ _ h)
  · rw [nbrs_of_ge ((relabel_size G hp).le.trans ge),act_of_ge _ ge,
      nbrs_of_ge (valid.size.le.trans ge),List.map_nil]

theorem relabel_valid (valid : G.ValidD Δ N) (hp : p.Valid N) :
    (relabel G p).ValidD Δ N := by
  refine ⟨relabel_size G hp,fun _ _ h => (bounds valid hp h).2,?_,?_,?_,?_⟩
  · intro u
    rw [relabel_nbrs valid hp]
    exact (valid.nodup _).map (act_injective _)
  · intro u v h
    obtain ⟨hu,hv⟩ := bounds valid hp h
    exact (relabel_adj valid hp hv hu).mpr (valid.symm _ _ ((relabel_adj valid hp hu hv).mp h))
  · intro u h
    have hu := (bounds valid hp h).1
    exact valid.irrefl _ ((relabel_adj valid hp hu hu).mp h)
  · intro u
    rw [relabel_nbrs valid hp,List.length_map]
    exact valid.deg _

theorem relabel_edgeR (valid : G.ValidD Δ N) (hp : p.Valid N)
    (levels : ∀ u < N, get lev (act (p.denote N) u) = get lev u)
    (r : ℕ) {u v : ℕ} (hu : u < N) (hv : v < N) :
    EdgeR (relabel G p) lev r u v ↔ EdgeR G lev r (act (p.denote N) u) (act (p.denote N) v) := by
  unfold EdgeR
  rw [relabel_adj valid hp hu hv,levels u hu,levels v hv]


/-- Transport the layered structure along a change of vertex labels.
The new roots are specified by the zero level in the new coordinates. -/
theorem relabel_layered_of {lev' : Array ℕ} {roots' : List ℕ}
    (hg : LayeredD Δ N G roots lev) (hp : p.Valid N)
    (levels : ∀ u < N, get lev (act (p.denote N) u) = get lev' u)
    (size : lev'.size = N) (zero : ∀ u < N, get lev' u = 0 ↔ u ∈ roots') :
    LayeredD Δ N (relabel G p) roots' lev' := by
  have pull {u w : ℕ} (hu : u < N) (a : Adj G (act (p.denote N) u) w) :
      ∃ v, Adj (relabel G p) u v ∧ get lev' v = get lev w := by
    have hw := hg.valid.lt _ _ a
    refine ⟨act (p.denote N)⁻¹ w,?_,?_⟩
    · rw [relabel_adj hg.valid hp hu (act_lt _ hw),act_act_inv]
      exact a
    · rw [← levels _ (act_lt _ hw),act_act_inv]
  have reach (u) (hu : u < N) : get lev' u < N := by
    rw [← levels u hu]
    exact hg.reach _ (act_lt _ hu)
  refine ⟨relabel_valid hg.valid hp,
    ⟨size,zero,?_,?_,fun u hu => (reach u hu).le⟩,reach,?_,hg.two_le⟩
  · intro u v a
    obtain ⟨hu,hv⟩ := bounds hg.valid hp a
    rw [← levels u hu,← levels v hv]
    exact hg.levels.adj_le _ _ ((relabel_adj hg.valid hp hu hv).mp a)
  · intro u hu pos lt
    rw [← levels u hu] at pos lt
    obtain ⟨w,a,step⟩ := hg.levels.wit _ (act_lt _ hu) pos lt
    obtain ⟨v,edge,level⟩ := pull hu a
    exact ⟨v,edge,by rw [level,step,levels u hu]⟩
  · intro u hu root
    obtain ⟨w,a,zw⟩ := hg.rootNb _ (act_lt _ hu) ((levels u hu).trans root)
    obtain ⟨v,edge,level⟩ := pull hu a
    exact ⟨v,edge,level.trans zw⟩

/-- A level-preserving permutation retains the level array and the
root set, even when it interchanges individual roots. -/
theorem relabel_layered (hg : LayeredD Δ N G roots lev) (hp : p.Valid N)
    (levels : ∀ u < N, get lev (act (p.denote N) u) = get lev u) :
    LayeredD Δ N (relabel G p) roots lev :=
  relabel_layered_of hg hp levels hg.levels.size hg.levels.zero_iff

end Placement

#print axioms Placement.relabel_adj
#print axioms Placement.relabel_edgeR
#print axioms Placement.relabel_layered_of
#print axioms Placement.relabel_layered
