import CanonicalAction

/-! # Ordering the next layer

The prefix transporter goes from chosen labels to input labels. List the
next vertices by their parent sets in the chosen labels, in the same
subset order as the panel. Within each class we use the original vertex
order. These ties do not affect the vertical edges.
-/

namespace Placement.Stage

open GraphIso GraphIso.Graph GraphIso.Sims Equiv
open GraphIso.Graph.Valence (nsub subSet)

variable (s : Stage)

abbrev nextPoints := levList s.lev s.N (s.r+1)
abbrev old (gs : GensData) (G : GraphData) := (s.transporter gs G).denote s.N

/-- Parents in the chosen prefix coordinates. -/
def parents (gs : GensData) (G : GraphData) (w : ℕ) : Finset ℕ :=
  (nb G s.lev s.r w).image (act (s.old gs G)⁻¹)

/-- New vertices with the i-th parent set. -/
def block (gs : GensData) (G : GraphData) (i : ℕ) : List ℕ :=
  cls G s.lev s.N s.r ((subSet s.Δ s.points i).image (act (s.old gs G)))

def newOrder (gs : GensData) (G : GraphData) : List ℕ :=
  (List.range (nsub s.Δ s.points)).flatMap (s.block gs G)

variable {s} {G H B : GraphData} {gs hs : GensData} {roots roots' : List ℕ}

theorem mem_block {i w : ℕ} :
    w ∈ s.block gs G i ↔ w ∈ s.nextPoints ∧ s.parents gs G w = subSet s.Δ s.points i := by
  rw [block,mem_cls,mem_levList,parents]
  constructor
  · rintro ⟨hw,lw,eq⟩
    refine ⟨⟨hw,lw⟩,?_⟩
    rw [eq,image_act_mul,inv_mul_cancel,image_act_one]
  · rintro ⟨⟨hw,lw⟩,eq⟩
    refine ⟨hw,lw,?_⟩
    rw [← eq,image_act_mul,mul_inv_cancel,image_act_one]

private theorem old_mem (h : G.ValidD s.Δ s.N) (eq : gs.denote s.N = s.group B) :
    s.old gs G ∈ s.group B :=
  (transporter_reads h eq).1

private theorem parent_set (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {w : ℕ} (hw : w ∈ s.nextPoints) :
    SubL s.lev s.Δ s.N s.r (s.parents gs G w) := by
  obtain ⟨lt,lw⟩ := mem_levList.mp hw
  exact subL_image (inv_mem (old_mem hg.valid eq)) (subL_nb hg lt lw)

private theorem nodup (s : Stage) (gs : GensData) (G : GraphData) :
    (s.newOrder gs G).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => nodup_cls _ _, ?_⟩
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj ne w wi wj
  have eq := (mem_block.mp wi).2.symm.trans (mem_block.mp wj).2
  exact ne (Valence.subAt_inj (Valence.pairwise_levList s.lev s.N s.r)
    (List.mem_range.mp hi) (List.mem_range.mp hj) eq)

/-- Every new vertex occurs once, including when the new layer is empty. -/
theorem newOrder_perm (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) : (s.newOrder gs G).Perm s.nextPoints := by
  apply (List.perm_ext_iff_of_nodup (s.nodup gs G) (nodup_levList _)).mpr
  intro w
  rw [newOrder,List.mem_flatMap]
  constructor
  · rintro ⟨_,_,h⟩
    exact (mem_block.mp h).1
  · intro hw
    have h := parent_set hg eq hw
    obtain ⟨i,hi,e⟩ := Valence.exists_subSet (Valence.pairwise_levList s.lev s.N s.r)
      (fun _ hu => mem_levList.mpr (h.2.2 _ hu)) h.2.1
    exact ⟨i,List.mem_range.mpr hi,mem_block.mpr ⟨hw,e.symm⟩⟩

private theorem empty_block (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {i : ℕ} (h : subSet s.Δ s.points i = ∅) :
    s.block gs G i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨level,parents⟩ := mem_block.mp hw
  have ne := (parent_set hg eq level).1
  rw [parents,h] at ne
  exact Finset.not_nonempty_empty ne

theorem block_length (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) {i : ℕ} (hi : i < nsub s.Δ s.points) :
    (s.block gs G i).length = (s.block hs H i).length := by
  rcases (subSet s.Δ s.points i).eq_empty_or_nonempty with empty | ne
  · rw [empty_block hg left empty,empty_block hh right empty]
  · exact (normalized hg hh left right same (Valence.subL_subSet hi ne)).1

private theorem block_parents (s : Stage) (gs : GensData) (G : GraphData) (i : ℕ) :
    (s.block gs G i).map (s.parents gs G) =
      List.replicate (s.block gs G i).length (subSet s.Δ s.points i) := by
  rw [← List.map_const']
  exact List.map_congr_left (fun _ hw => (mem_block.mp hw).2)

/-- Position by position, the two lists have the same parent sets in
chosen coordinates. This uses only the lengths of the twin classes. -/
theorem ordered_parents (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) :
    (s.newOrder gs G).map (s.parents gs G) = (s.newOrder hs H).map (s.parents hs H) := by
  rw [newOrder,newOrder,List.map_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [block_parents,block_parents,block_length hg hh left right same (List.mem_range.mp hi)]


/-! ## The permutation carrying chosen labels to the input -/

/-- Relabel the new vertices by rank in their lists, using t elsewhere. -/
def place (s : Stage) (t : Perm (Fin s.N)) (xs ys : List ℕ) (u : ℕ) : ℕ :=
  if get s.lev u = s.r+1 then ys.getD (xs.idxOf u) 0 else act t u

private theorem place_spec {xs ys : List ℕ} {t : Perm (Fin s.N)} (ht : t ∈ s.group B)
    (px : xs.Perm s.nextPoints) (py : ys.Perm s.nextPoints) {u : ℕ} (hu : u < s.N) :
    s.place t xs ys u < s.N ∧ get s.lev (s.place t xs ys u) = get s.lev u ∧
    s.place t⁻¹ ys xs (s.place t xs ys u) = u := by
  by_cases level : get s.lev u = s.r+1
  · have hx := px.mem_iff.mpr (mem_levList.mpr ⟨hu,level⟩)
    have lt : xs.idxOf u < ys.length := by
      rw [py.length_eq,← px.length_eq]
      exact List.idxOf_lt_length_of_mem hx
    obtain ⟨bnd,lw⟩ := mem_levList.mp (py.mem_iff.mp (getD_mem lt))
    have nd : ys.Nodup := py.nodup_iff.mpr (nodup_levList _)
    have idx : ys.idxOf (ys.getD (xs.idxOf u) 0) = xs.idxOf u := by
      rw [List.getD_eq_getElem _ _ lt,nd.idxOf_getElem _ lt]
    simp only [place,level,lw,↓reduceIte,idx,getD_idxOf hx]
    exact ⟨bnd,trivial,trivial⟩
  · have same := ht.2.1 u hu
    simp only [place,same,level,↓reduceIte,act_inv_act]
    exact ⟨act_lt t hu,trivial,trivial⟩

/-- The forward array reads the input in canonical order. -/
def placement (s : Stage) (gs : GensData) (G : GraphData) : PermData :=
  GraphIso.Graph.PermData.ofFun s.N
    (s.place (s.old gs G) s.nextPoints (s.newOrder gs G))
    (s.place (s.old gs G)⁻¹ (s.newOrder gs G) s.nextPoints)

abbrev perm (s : Stage) (gs : GensData) (G : GraphData) := (s.placement gs G).denote s.N

private theorem place_pair (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) :
    InvPair s.N (s.place (s.old gs G) s.nextPoints (s.newOrder gs G))
      (s.place (s.old gs G)⁻¹ (s.newOrder gs G) s.nextPoints) := by
  have p := newOrder_perm hg eq
  have tr := old_mem hg.valid eq
  have f (u) (hu : u < s.N) := place_spec tr (.refl _) p hu
  have b (u) (hu : u < s.N) := place_spec (inv_mem tr) p (.refl _) hu
  refine ⟨fun i hi => (f i hi).1,fun i hi => (b i hi).1,
    fun i hi => (f i hi).2.2,fun i hi => ?_⟩
  simpa only [inv_inv] using (b i hi).2.2

theorem placement_valid (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) : (s.placement gs G).Valid s.N :=
  valid_ofFun (place_pair hg eq)

theorem act_perm (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {u : ℕ} (hu : u < s.N) :
    act (s.perm gs G) u = s.place (s.old gs G) s.nextPoints (s.newOrder gs G) u :=
  act_denote_ofFun (place_pair hg eq) hu

theorem perm_level (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {u : ℕ} (hu : u < s.N) :
    get s.lev (act (s.perm gs G) u) = get s.lev u := by
  rw [act_perm hg eq hu]
  exact (place_spec (old_mem hg.valid eq) (.refl _) (newOrder_perm hg eq) hu).2.1

theorem perm_old (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {u : ℕ} (hu : u < s.N) (lu : get s.lev u ≤ s.r) :
    act (s.perm gs G) u = act (s.old gs G) u := by
  rw [act_perm hg eq hu,place,ite_eq_right (by omega)]

theorem perm_later (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {u : ℕ} (hu : u < s.N) (lu : s.r+1 < get s.lev u) :
    act (s.perm gs G) u = u := by
  rw [act_perm hg eq hu,place,ite_eq_right (by omega)]
  exact (old_mem hg.valid eq).1 u hu (by omega)


/-! ## Edges through the next layer -/

private theorem parents_at (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {w : ℕ} (hw : w < s.N) (lw : get s.lev w = s.r+1) :
    s.parents gs G (act (s.perm gs G) w) =
      ((s.newOrder gs G).map (s.parents gs G)).getD (s.nextPoints.idxOf w) ∅ := by
  have hi : s.nextPoints.idxOf w < (s.newOrder gs G).length := by
    rw [(newOrder_perm hg eq).length_eq]
    exact List.idxOf_lt_length_of_mem (mem_levList.mpr ⟨hw,lw⟩)
  rw [act_perm hg eq hw,place,ite_eq_left lw,List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by rwa [List.length_map]),List.getElem_map]

/-- All edges from a new vertex to earlier levels are recorded by
the parent set. An edge cannot skip a level. -/
theorem vertical (hg : LayeredD s.Δ s.N G roots s.lev)
    (eq : gs.denote s.N = s.group B) {w u : ℕ} (hw : w < s.N) (hu : u < s.N)
    (lw : get s.lev w = s.r+1) (lu : get s.lev u ≤ s.r) :
    Adj G (act (s.perm gs G) w) (act (s.perm gs G) u) ↔
      u ∈ s.parents gs G (act (s.perm gs G) w) := by
  have level := (old_mem hg.valid eq).2.1 u hu
  rw [perm_old hg eq hu lu,parents,Finset.mem_image]
  constructor
  · intro h
    have bound := hg.levels.adj_le _ _ h
    rw [perm_level hg eq hw,lw,level] at bound
    exact ⟨_,mem_nb.mpr ⟨h,by omega⟩,act_inv_act _ _⟩
  · rintro ⟨v,hv,rfl⟩
    rw [act_act_inv]
    exact (mem_nb.mp hv).1

theorem vertical_iff (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) {w u : ℕ} (hw : w < s.N) (hu : u < s.N)
    (lw : get s.lev w = s.r+1) (lu : get s.lev u ≤ s.r) :
    Adj G (act (s.perm gs G) w) (act (s.perm gs G) u) ↔
      Adj H (act (s.perm hs H) w) (act (s.perm hs H) u) := by
  rw [vertical hg left hw hu lw lu,vertical hh right hw hu lw lu,
    parents_at hg left hw lw,parents_at hh right hw lw,ordered_parents hg hh left right same]

private theorem horizontal_iff (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) {u v : ℕ} (hu : u < s.N) (hv : v < s.N)
    (lu : get s.lev u = s.r) (lv : get s.lev v = s.r) :
    Adj G (act (s.old gs G) u) (act (s.old gs G) v) ↔
      Adj H (act (s.old hs H) u) (act (s.old hs H) v) := by
  by_cases e : u = v
  · subst v
    exact iff_of_false (hg.valid.irrefl _) (hh.valid.irrefl _)
  have pair : SubL s.lev s.Δ s.N s.r {u,v} := by
    refine ⟨⟨u,by simp⟩,by rw [Finset.card_pair e]; exact hg.two_le,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨hu,lu⟩
    · exact ⟨hv,lv⟩
  have edges := (normalized hg hh left right same pair).2
  rw [← isEdge_pair hg.valid ((act_injective _).ne e),
    ← isEdge_pair hh.valid ((act_injective _).ne e)]
  simpa only [Finset.image_insert,Finset.image_singleton] using edges


private theorem prefix_adj (hg : LayeredD s.Δ s.N G roots s.lev) (fg : s.Prefix B G)
    (left : gs.denote s.N = s.group B) {u v : ℕ} (hu : u < s.N) (hv : v < s.N)
    (lu : get s.lev u ≤ s.r) (lv : get s.lev v ≤ s.r)
    (earlier : get s.lev u < s.r ∨ get s.lev v < s.r) :
    Adj G (act (s.old gs G) u) (act (s.old gs G) v) ↔ EdgeR B s.lev s.r u v := by
  have tr := old_mem hg.valid left
  rw [← tr.2.2 u v hu hv,fg _ _ (act_lt _ hu) (act_lt _ hv)]
  unfold EdgeR
  rw [tr.2.1 u hu,tr.2.1 v hv]
  exact ⟨fun a => ⟨a,lu,lv,by omega⟩,fun h => h.1⟩

/-- Once the prefix is in common coordinates, matching the panel
gives exactly the same next prefix in the two computed permutations. -/
theorem next_edges (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (fg : s.Prefix B G) (fh : s.Prefix B H)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) {u v : ℕ} (hu : u < s.N) (hv : v < s.N) :
    EdgeR G s.lev (s.r+1) (act (s.perm gs G) u) (act (s.perm gs G) v) ↔
      EdgeR H s.lev (s.r+1) (act (s.perm hs H) u) (act (s.perm hs H) v) := by
  unfold EdgeR
  rw [perm_level hg left hu,perm_level hg left hv,perm_level hh right hu,perm_level hh right hv]
  apply and_congr_left
  rintro ⟨lu,lv,low⟩
  rcases Nat.lt_or_eq_of_le lu with lu|lu
  · rcases Nat.lt_or_eq_of_le lv with lv|lv
    · have a := Nat.le_of_lt_succ lu
      have b := Nat.le_of_lt_succ lv
      rw [perm_old hg left hu a,perm_old hg left hv b,perm_old hh right hu a,perm_old hh right hv b]
      by_cases earlier : get s.lev u < s.r ∨ get s.lev v < s.r
      · rw [prefix_adj hg fg left hu hv a b earlier,prefix_adj hh fh right hu hv a b earlier]
      · exact horizontal_iff hg hh left right same hu hv (by omega) (by omega)
    · have flip := vertical_iff hg hh left right same hv hu lv (Nat.le_of_lt_succ lu)
      exact ⟨fun e => hh.valid.symm _ _ (flip.mp (hg.valid.symm _ _ e)),
        fun e => hg.valid.symm _ _ (flip.mpr (hh.valid.symm _ _ e))⟩
  · exact vertical_iff hg hh left right same hu hv lu (by omega)

/-- The two actual permutations witness the converse as well.
Equal panels yield a level-preserving isomorphism of extensions. -/
theorem relabels_of_code (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (fg : s.Prefix B G) (fh : s.Prefix B H)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) :
    s.Relabels G H (s.perm hs H * (s.perm gs G)⁻¹) := by
  constructor
  · intro u hu
    rw [act_mul,perm_level hh right (act_lt _ hu)]
    exact lev_inv (fun _ hv => perm_level hg left hv) u hu
  · intro u v hu hv
    have e := next_edges hg hh fg fh left right same
      (act_lt (s.perm gs G)⁻¹ hu) (act_lt (s.perm gs G)⁻¹ hv)
    rw [act_act_inv,act_act_inv] at e
    rwa [act_mul,act_mul]

theorem code_iff_relabels (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (fg : s.Prefix B G) (fh : s.Prefix B H)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B) :
    s.code gs G = s.code hs H ↔ ∃ p, s.Relabels G H p :=
  ⟨fun same => ⟨_,relabels_of_code hg hh fg fh left right same⟩,
    fun ⟨_,e⟩ => (e.invariant hg hh fg fh left right).1⟩

end Placement.Stage

#print axioms Placement.Stage.newOrder_perm
#print axioms Placement.Stage.ordered_parents
#print axioms Placement.Stage.placement_valid
#print axioms Placement.Stage.next_edges
#print axioms Placement.Stage.code_iff_relabels
