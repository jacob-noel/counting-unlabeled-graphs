import WindowSelector
import GraphIso.Valence.Ind
import GraphIso.Graph.Twins

/-! # Canonical attachment data in an old layer's coordinates

Fix the labels of the prefix through layer r, with its last horizontal
edges still to be inserted. Lee's induced action puts the old vertices
first and their bounded subsets afterwards. Only the latter positions
are compared. They encode both the horizontal edges and the numbers of
new vertices with each neighborhood.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims Equiv
open GraphIso.Graph.Valence (nsub subSet)

/-- Coordinates shared by two proposed extensions of the same prefix. -/
structure Stage where
  N : ℕ
  Δ : ℕ
  lev : Array ℕ
  r : ℕ

namespace Stage

variable (s : Stage)

abbrev points := levList s.lev s.N s.r
abbrev size := Valence.domSize s.Δ s.N s.points
abbrev window := Valence.subWin s.Δ s.N s.points
abbrev group (B : GraphData) := AutR s.N B s.lev s.r

def generators (gs : GensData) : GensData := gs.map (Valence.indData s.Δ s.N s.points)
def data (G : GraphData) : StrData := Valence.xArr s.Δ G s.lev s.N s.r s.points
def selected (gs : GensData) (G : GraphData) : StrData :=
  (selectWindow s.size (s.generators gs) s.window.1 (s.data G)).word

/-- The pair supplied by the actual window labeler. -/
def labels (gs : GensData) (G : GraphData) :=
  label s.size (s.generators gs) s.window.1 (s.data G)

/-- Remove the subset positions to obtain a permutation of old labels. -/
def transporter (gs : GensData) (G : GraphData) :=
  PermData.truncTo s.N (s.labels gs G).1

/-- Entries of the subset panel, in the fixed order of the domain. -/
def panel (z : StrData) : List ℕ :=
  (List.range (nsub s.Δ s.points)).map fun i => get z (s.N+i)

def code (gs : GensData) (G : GraphData) := s.panel (s.selected gs G)

variable {s} {gs hs : GensData} {G H B : GraphData} {roots roots' : List ℕ}

private theorem maps (s : Stage) (B : GraphData) :
    ∀ g ∈ s.group B, MapsL s.points g := fun _ h => mapsL_of_autR h

def induced (s : Stage) (B : GraphData) :=
  Valence.indHom s.Δ (Valence.pairwise_levList s.lev s.N s.r) (s.maps B)

theorem generated (eq : gs.denote s.N = s.group B) :
    (s.generators gs).denote s.size = (s.induced B).range :=
  Valence.denote_map_indData' (Valence.pairwise_levList s.lev s.N s.r) (s.maps B) eq

theorem input (eq : gs.denote s.N = s.group B) :
    Input s.size (s.generators gs) s.window.1 := by
  have w : s.window.Valid s.size := Valence.valid_subWin
  refine ⟨WinData.valid_ofPoints w.nodup w.lt,?_,?_⟩
  · apply Valence.allValid_map_indData (Valence.pairwise_levList s.lev s.N s.r)
    rw [eq]
    exact s.maps B
  · rw [generated eq]
    exact Valence.isInvariant_subWin (Valence.pairwise_levList s.lev s.N s.r) (s.maps B)

/-- A vertex in the new layer has at least one parent. -/
private theorem empty_entry (h : LayeredD s.Δ s.N G roots s.lev) :
    xval G s.lev s.Δ s.N s.r ∅ = 0 := by
  have empty : cls G s.lev s.N s.r ∅ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨lt,level,e⟩ := mem_cls.mp hw
    have nonempty := (subL_nb h lt level).1
    rw [e] at nonempty
    exact Finset.not_nonempty_empty nonempty
  simp [xval,cnt,empty,IsEdge]

private theorem window_iff {p : Fin s.size → Prop} :
    (∀ i ∈ ptsSet s.size s.window.1, p i) ↔
      ∀ j, ∀ h : j < nsub s.Δ s.points, p ⟨s.N+j,Nat.add_lt_add_left h _⟩ := by
  constructor
  · intro h j hj
    exact h _ (Valence.mem_subWin.mpr (Nat.le_add_right _ _))
  · intro h i hi
    have lo : s.N ≤ i.val := Valence.mem_subWin.mp hi
    have up : i.val < s.N + nsub s.Δ s.points := i.isLt
    have eq : i = ⟨s.N+(i.val-s.N),Nat.add_lt_add_left (by omega) s.N⟩ := Fin.ext (by simp; omega)
    rw [eq]
    exact h _ (by omega)

private theorem panel_eq {z w : StrData} :
    s.panel z = s.panel w ↔ Set.EqOn (z.denote s.size) (w.denote s.size)
      (ptsSet s.size s.window.1) := by
  change _ ↔ ∀ i ∈ ptsSet s.size s.window.1, z.denote s.size i = w.denote s.size i
  rw [window_iff]
  simp only [panel,List.map_inj_left,List.mem_range,StrData.denote]

/-- Reading an entry after applying an old automorphism amounts to
taking the image of its neighborhood as a set. -/
private theorem matches_iff (h : G.ValidD s.Δ s.N) (g : s.group B) {z : StrData} :
    Matches (ptsSet s.size s.window.1) (s.induced B g)
      (z.denote s.size) ((s.data G).denote s.size) ↔
    ∀ j < nsub s.Δ s.points, get z (s.N+j) =
      xval G s.lev s.Δ s.N s.r ((subSet s.Δ s.points j).image (act (g : Perm (Fin s.N)))) := by
  have order := Valence.pairwise_levList s.lev s.N s.r
  have maps := s.maps B g.val g.2
  have pos (j) (hj : j < nsub s.Δ s.points) :
      ((s.induced B g) ⟨s.N+j,Nat.add_lt_add_left hj _⟩).val =
        s.N + Valence.subImg s.Δ s.N s.points g.val j := by
    have lt : s.N+j < s.size := Nat.add_lt_add_left hj _
    rw [← act_of_lt _ lt,induced,Valence.act_indHom _ _ g lt,
      Valence.indFun_ge (Nat.le_add_right _ _) lt,Nat.add_sub_cancel_left]
  unfold Matches
  rw [window_iff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  simp only [StrData.denote,pos j hj,data]
  rw [Valence.get_xArr_sub h order (Valence.subImg_lt order maps hj),
    Valence.subSet_subImg order maps hj]

/-- The two fields encoded at each nonempty subset. -/
def Carries (s : Stage) (G H : GraphData) (g : Perm (Fin s.N)) : Prop :=
  ∀ T, SubL s.lev s.Δ s.N s.r T →
    cnt G s.lev s.N s.r T = cnt H s.lev s.N s.r (T.image (act g)) ∧
    (IsEdge G T ↔ IsEdge H (T.image (act g)))

private theorem fields (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    {T U : Finset ℕ} (ht : T.Nonempty) (hu : U.Nonempty) :
    xval G s.lev s.Δ s.N s.r T = xval H s.lev s.Δ s.N s.r U ↔
      cnt G s.lev s.N s.r T = cnt H s.lev s.N s.r U ∧ (IsEdge G T ↔ IsEdge H U) := by
  have a := cnt_le hg (r := s.r) ht
  have b := cnt_le hh (r := s.r) hu
  unfold xval
  by_cases e : IsEdge G T <;> by_cases f : IsEdge H U <;> simp [e,f] <;> omega

theorem matched_iff (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev) (g : s.group B) :
    Matches (ptsSet s.size s.window.1) (s.induced B g)
      ((s.data G).denote s.size) ((s.data H).denote s.size) ↔ s.Carries G H g := by
  rw [matches_iff hh.valid]
  have order := Valence.pairwise_levList s.lev s.N s.r
  constructor
  · intro h T hT
    obtain ⟨j,hj,rfl⟩ := Valence.exists_subSet order
      (fun u hu => mem_levList.mpr (hT.2.2 _ hu)) hT.2.1
    have e := h j hj
    rw [data,Valence.get_xArr_sub hg.valid order hj] at e
    exact (fields hg hh hT.1 (hT.1.image _)).mp e
  · intro h j hj
    rw [data,Valence.get_xArr_sub hg.valid order hj]
    rcases (subSet s.Δ s.points j).eq_empty_or_nonempty with e|ne
    · rw [e,Finset.image_empty,empty_entry hg,empty_entry hh]
    · exact (fields hg hh ne (ne.image _)).mpr (h _ (Valence.subL_subSet hj ne))

/-- The selected panel is a complete invariant for the attachment
data under the symmetry group of the fixed prefix B. The two runs may
be given unrelated generating lists for that group. -/
theorem code_iff (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B) :
    s.code gs G = s.code hs H ↔ ∃ g ∈ s.group B, s.Carries G H g := by
  rw [code,code,panel_eq,selected,selected,
    select_iff (input left) (input right) ((generated left).trans (generated right).symm) rfl,
    generated left]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,matchG⟩
    exact ⟨g,g.2,(matched_iff hg hh g).mp matchG⟩
  · rintro ⟨g,hg',acts⟩
    let p : s.group B := ⟨g,hg'⟩
    exact ⟨_,⟨p,rfl⟩,(matched_iff hg hh p).mpr acts⟩


/-- The stabilizer generators on the prefix, in the selected coordinates. -/
def stabilizer (s : Stage) (gs : GensData) (G : GraphData) : GensData :=
  (s.labels gs G).2.map (PermData.truncTo s.N)

/-- Read the old permutation from any element of the induced group. -/
private theorem truncate {d : PermData} (hd : d.Valid s.size)
    (mem : d.denote s.size ∈ (s.induced B).range) :
    (d.truncTo s.N).Valid s.N ∧ ∃ g : s.group B,
      (d.truncTo s.N).denote s.N = g.val ∧ s.induced B g = d.denote s.size := by
  obtain ⟨g,eg⟩ := mem
  obtain ⟨hv,he⟩ := truncTo_spec hd (show s.N ≤ s.size from Nat.le_add_right _ _)
    (g := g.val) (fun i hi => by rw [← eg,induced,Valence.act_indHom_lt _ _ g hi])
  exact ⟨hv,g,he,eg⟩

theorem transporter_spec (eq : gs.denote s.N = s.group B) (G : GraphData) :
    (s.transporter gs G).Valid s.N ∧ ∃ t : s.group B,
      (s.transporter gs G).denote s.N = t.val ∧
      s.induced B t = (s.labels gs G).1.denote s.size := by
  have moved := label_spec (input eq) (s.data G)
  have hm := moved.mem
  rw [generated eq] at hm
  exact truncate moved.valid hm

private theorem read_generator (eq : gs.denote s.N = s.group B)
    {d : PermData} (hd : d ∈ (s.labels gs G).2) :
    (d.truncTo s.N).Valid s.N ∧ ∃ g : s.group B,
      (d.truncTo s.N).denote s.N = g.val ∧ s.induced B g = d.denote s.size := by
  have moved := label_spec (input eq) (s.data G)
  have hm : d.denote s.size ∈ aut (input eq).inv ((s.selected gs G).denote s.size) := by
    rw [selected,← moved.group]
    exact GensData.mem_denote_of_mem hd
  apply truncate (moved.good d hd)
  rw [← generated eq]
  exact ((mem_aut _).mp hm).1

/-- Restricting the generators loses none of the stabilizer:
the old action is faithful on the first N positions. -/
theorem stabilizer_spec (eq : gs.denote s.N = s.group B) (G : GraphData) :
    (s.stabilizer gs G).AllValid s.N ∧
    (s.stabilizer gs G).denote s.N =
      (((s.labels gs G).2.denote s.size).comap (s.induced B)).map (s.group B).subtype := by
  constructor
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact (read_generator eq ha).1
  apply le_antisymm
  · rw [GensData.denote_le_iff]
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    obtain ⟨g,eg,e⟩ := (read_generator eq ha).2
    refine ⟨g,?_,eg.symm⟩
    change s.induced B g ∈ (s.labels gs G).2.denote s.size
    rw [e]
    exact GensData.mem_denote_of_mem ha
  rintro _ ⟨g,hg,rfl⟩
  have lift : ∀ x ∈ (s.labels gs G).2.denote s.size, ∃ y : s.group B,
      y.val ∈ (s.stabilizer gs G).denote s.N ∧ s.induced B y = x := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d,hd,rfl⟩ := hx
      obtain ⟨y,ey,e⟩ := (read_generator eq hd).2
      refine ⟨y,?_,e⟩
      rw [← ey]
      exact GensData.mem_denote_of_mem (List.mem_map.mpr ⟨d,hd,rfl⟩)
    | one => exact ⟨1,one_mem _,map_one _⟩
    | mul _ _ _ _ p q =>
      obtain ⟨a,ha,rfl⟩ := p
      obtain ⟨b,hb,rfl⟩ := q
      exact ⟨a*b,mul_mem ha hb,map_mul _ _ _⟩
    | inv _ _ p =>
      obtain ⟨a,ha,rfl⟩ := p
      exact ⟨a⁻¹,inv_mem ha,map_inv _ _⟩
  obtain ⟨y,hy,e⟩ := lift (s.induced B g) hg
  have : y = g := Valence.indHom_injective _ _ e
  exact this ▸ hy


/-- A labeling is in the returned prefix coset exactly when reading
the extension in that labeling gives the chosen attachment panel. -/
theorem coset_iff (h : G.ValidD s.Δ s.N) (eq : gs.denote s.N = s.group B)
    (g : Perm (Fin s.N)) :
    ((s.transporter gs G).denote s.N)⁻¹ * g ∈ (s.stabilizer gs G).denote s.N ↔
    g ∈ s.group B ∧ ∀ j < nsub s.Δ s.points, get (s.selected gs G) (s.N+j) =
      xval G s.lev s.Δ s.N s.r ((subSet s.Δ s.points j).image (act g)) := by
  obtain ⟨t,et,te⟩ := (transporter_spec eq G).2
  rw [et,(stabilizer_spec eq G).2]
  by_cases hg : g ∈ s.group B
  · let p : s.group B := ⟨g,hg⟩
    have mem : s.induced B p ∈ (s.generators gs).denote s.size := by
      rw [generated eq]
      exact ⟨p,rfl⟩
    have coset := label_coset (input eq) (s.data G) (s.induced B p)
    rw [and_iff_right mem] at coset
    rw [and_iff_right hg,← matches_iff h p]
    refine Iff.trans ?_ coset
    change _ ↔ ((s.labels gs G).1.denote s.size)⁻¹ * s.induced B p ∈
      (s.labels gs G).2.denote s.size
    rw [← te,← map_inv,← map_mul]
    constructor
    · rintro ⟨y,hy,ey⟩
      have e : y = t⁻¹ * p := Subtype.ext ey
      subst y
      exact hy
    · intro hmem
      exact ⟨t⁻¹*p,hmem,rfl⟩
  · apply iff_of_false _ (fun h => hg h.1)
    rintro ⟨y,_,ey⟩
    change y.val = t.val⁻¹ * g at ey
    have hm := (s.group B).mul_mem t.2 y.2
    rw [ey,mul_inv_cancel_left] at hm
    exact hg hm

/-- In the coordinates of the returned transporter, the actual
attachment data agree with every entry of the chosen panel. -/
theorem transporter_reads (h : G.ValidD s.Δ s.N) (eq : gs.denote s.N = s.group B) :
    let t := (s.transporter gs G).denote s.N
    t ∈ s.group B ∧ ∀ j < nsub s.Δ s.points, get (s.selected gs G) (s.N+j) =
      xval G s.lev s.Δ s.N s.r ((subSet s.Δ s.points j).image (act t)) := by
  apply (coset_iff h eq _).mp
  rw [inv_mul_cancel]
  exact one_mem _


/-- The two outputs agree on both fields in the same coordinates. -/
theorem normalized (hg : LayeredD s.Δ s.N G roots s.lev)
    (hh : LayeredD s.Δ s.N H roots' s.lev)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) {T : Finset ℕ} (hT : SubL s.lev s.Δ s.N s.r T) :
    let U := T.image (act ((s.transporter gs G).denote s.N))
    let V := T.image (act ((s.transporter hs H).denote s.N))
    cnt G s.lev s.N s.r U = cnt H s.lev s.N s.r V ∧ (IsEdge G U ↔ IsEdge H V) := by
  obtain ⟨j,hj,rfl⟩ := Valence.exists_subSet (Valence.pairwise_levList s.lev s.N s.r)
    (fun u hu => mem_levList.mpr (hT.2.2 _ hu)) hT.2.1
  have hi : (⟨s.N+j,Nat.add_lt_add_left hj _⟩ : Fin s.size) ∈ ptsSet s.size s.window.1 :=
    Valence.mem_subWin.mpr (Nat.le_add_right _ _)
  have e := panel_eq.mp same hi
  apply (fields hg hh (hT.1.image _) (hT.1.image _)).mp
  rw [← (transporter_reads hg.valid left).2 j hj,← (transporter_reads hh.valid right).2 j hj]
  exact e

/-- The symmetry group in the new coordinates is determined by the
panel, even when the two runs use different transversals. -/
theorem stabilizer_eq (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B)
    (same : s.code gs G = s.code hs H) :
    (s.stabilizer gs G).denote s.N = (s.stabilizer hs H).denote s.N := by
  have e := panel_eq.mp same
  have eq : (s.labels gs G).2.denote s.size = (s.labels hs H).2.denote s.size := by
    rw [labels,labels,(label_spec (input left) (s.data G)).group,
      (label_spec (input right) (s.data H)).group]
    ext g
    rw [mem_aut,mem_aut]
    have gen := (generated left).trans (generated right).symm
    rw [← gen]
    apply and_congr_right
    intro hg
    unfold Matches
    refine forall_congr' fun u => forall_congr' fun hu => ?_
    exact ⟨fun h => (e hu).symm.trans (h.trans (e ((input left).inv _ hg u hu))),
      fun h => (e hu).trans (h.trans (e ((input left).inv _ hg u hu)).symm)⟩
  rw [(stabilizer_spec left G).2,(stabilizer_spec right H).2,eq]


/-- Two extensions start with the same labeled prefix. -/
def Prefix (s : Stage) (B G : GraphData) : Prop :=
  ∀ u v, u < s.N → v < s.N → (EdgeR B s.lev s.r u v ↔ EdgeR G s.lev s.r u v)

/-- An isomorphism through the new layer, in coordinates where the
level arrays have already been identified. Its action on later
levels is irrelevant. -/
structure Relabels (s : Stage) (G H : GraphData) (p : Perm (Fin s.N)) : Prop where
  level : ∀ u < s.N, get s.lev (act p u) = get s.lev u
  edge : ∀ u v, u < s.N → v < s.N →
    (EdgeR G s.lev (s.r+1) u v ↔ EdgeR H s.lev (s.r+1) (act p u) (act p v))

namespace Relabels

variable {p : Perm (Fin s.N)}

theorem symm (e : s.Relabels G H p) : s.Relabels H G p⁻¹ := by
  refine ⟨lev_inv e.level,fun u v hu hv => ?_⟩
  have atInv := e.edge _ _ (act_lt p⁻¹ hu) (act_lt p⁻¹ hv)
  rw [act_act_inv,act_act_inv] at atInv
  exact atInv.symm

private theorem adj (e : s.Relabels G H p) {u v : ℕ} (hu : u < s.N) (hv : v < s.N)
    (lu : get s.lev u ≤ s.r+1) (lv : get s.lev v ≤ s.r) :
    Adj G u v ↔ Adj H (act p u) (act p v) := by
  rw [← edgeR_iff_adj' lu lv, e.edge u v hu hv, edgeR_iff_adj']
  · rwa [e.level u hu]
  · rwa [e.level v hv]

private theorem nb_subset (e : s.Relabels G H p) (h : G.ValidD s.Δ s.N)
    {w : ℕ} (hw : w < s.N) (lw : get s.lev w = s.r+1) :
    (nb G s.lev s.r w).image (act p) ⊆ nb H s.lev s.r (act p w) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a,lu⟩ := mem_nb.mp hu
  have lt := h.lt _ _ a
  exact mem_nb.mpr ⟨(e.adj hw lt lw.le lu.le).mp a,(e.level u lt).trans lu⟩

theorem nb_eq (e : s.Relabels G H p) (hg : G.ValidD s.Δ s.N) (hh : H.ValidD s.Δ s.N)
    {w : ℕ} (hw : w < s.N) (lw : get s.lev w = s.r+1) :
    (nb G s.lev s.r w).image (act p) = nb H s.lev s.r (act p w) := by
  refine Finset.Subset.antisymm (e.nb_subset hg hw lw) ?_
  have inv := e.symm.nb_subset hh (act_lt p hw) ((e.level w hw).trans lw)
  rw [act_inv_act] at inv
  exact fun u hu => Finset.mem_image.mpr
    ⟨act p⁻¹ u,inv (Finset.mem_image_of_mem _ hu),act_act_inv p u⟩

private theorem cnt_le (e : s.Relabels G H p) (hg : G.ValidD s.Δ s.N)
    (hh : H.ValidD s.Δ s.N) (T : Finset ℕ) :
    cnt G s.lev s.N s.r T ≤ cnt H s.lev s.N s.r (T.image (act p)) := by
  have sub : (cls G s.lev s.N s.r T).map (act p) ⊆ cls H s.lev s.N s.r (T.image (act p)) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lt,lw,neigh⟩ := mem_cls.mp hw
    refine mem_cls.mpr ⟨act_lt p lt,(e.level w lt).trans lw,?_⟩
    rw [← e.nb_eq hg hh lt lw,neigh]
  have nodup := (nodup_cls (G := G) (lev := s.lev) (N := s.N) s.r T).map (act_injective p)
  simpa only [cnt,List.length_map] using (List.subperm_of_subset nodup sub).length_le

theorem carries (e : s.Relabels G H p) (hg : G.ValidD s.Δ s.N) (hh : H.ValidD s.Δ s.N) :
    s.Carries G H p := by
  intro T hT
  constructor
  · refine le_antisymm (e.cnt_le hg hh T) ?_
    have rev := e.symm.cnt_le hh hg (T.image (act p))
    rwa [image_act_mul,inv_mul_cancel,image_act_one] at rev
  · have edge (u) (hu : u ∈ T) (v) (hv : v ∈ T) : Adj G u v ↔ Adj H (act p u) (act p v) := by
      obtain ⟨lt,lu⟩ := hT.2.2 u hu
      obtain ⟨lt',lv⟩ := hT.2.2 v hv
      exact e.adj lt lt' (by omega) lv.le
    unfold IsEdge
    rw [Finset.card_image_of_injective _ (act_injective p)]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨u,hu,v,hv,a⟩
      exact ⟨_,Finset.mem_image_of_mem _ hu,_,Finset.mem_image_of_mem _ hv,(edge u hu v hv).mp a⟩
    · rintro ⟨x,hx,y,hy,a⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨u,hu,v,hv,(edge u hu v hv).mpr a⟩


/-- An isomorphism of two extensions need not be an automorphism of
either. Restrict its underlying permutation using Lee's resFun. -/
def restriction (e : s.Relabels G H p) : Perm (Fin s.N) where
  toFun v := ⟨resFun s.lev s.r p v,resFun_lt p v.isLt⟩
  invFun v := ⟨resFun s.lev s.r p⁻¹ v,resFun_lt p⁻¹ v.isLt⟩
  left_inv v := Fin.ext (resFun_resFun e.level v.isLt)
  right_inv v := Fin.ext (by
    have inv := resFun_resFun (r := s.r) (g := p⁻¹) e.symm.level v.isLt
    rwa [inv_inv] at inv)

private theorem restricts (e : s.Relabels G H p) {u : ℕ} (hu : u < s.N) :
    act e.restriction u = if get s.lev u ≤ s.r then act p u else u := by
  rw [act_of_lt _ hu]
  rfl

theorem restriction_mem (e : s.Relabels G H p) (fg : s.Prefix B G) (fh : s.Prefix B H) :
    e.restriction ∈ s.group B := by
  have level (u) (hu : u < s.N) : get s.lev (act e.restriction u) = get s.lev u := by
    rw [e.restricts hu]
    split
    · exact e.level u hu
    · rfl
  refine ⟨fun u hu high => ?_,level,fun u v hu hv => ?_⟩
  · rw [e.restricts hu,ite_eq_right (Nat.not_le_of_gt high)]
  rw [fh _ _ (act_lt _ hu) (act_lt _ hv),fg u v hu hv]
  unfold EdgeR
  rw [level u hu,level v hv]
  by_cases low : get s.lev u ≤ s.r ∧ get s.lev v ≤ s.r
  · rw [e.restricts hu,ite_eq_left low.1,e.restricts hv,ite_eq_left low.2,
      e.adj hu hv (Nat.le.step low.1) low.2]
  · exact iff_of_false (fun h => low ⟨h.2.1,h.2.2.1⟩) (fun h => low ⟨h.2.1,h.2.2.1⟩)

theorem restriction_carries (e : s.Relabels G H p)
    (hg : G.ValidD s.Δ s.N) (hh : H.ValidD s.Δ s.N) :
    s.Carries G H e.restriction := by
  intro T hT
  have eq : T.image (act e.restriction) = T.image (act p) := by
    apply Finset.image_congr
    intro u hu
    obtain ⟨lt,lu⟩ := hT.2.2 _ hu
    rw [e.restricts lt,ite_eq_left lu.le]
  rw [eq]
  exact e.carries hg hh T hT

/-- One-step invariance under graph relabeling. The selected
attachment panel and its old-coordinate symmetry group are the same
for both extensions of the already identified prefix. -/
theorem invariant (e : s.Relabels G H p)
    (hg : LayeredD s.Δ s.N G roots s.lev) (hh : LayeredD s.Δ s.N H roots' s.lev)
    (fg : s.Prefix B G) (fh : s.Prefix B H)
    (left : gs.denote s.N = s.group B) (right : hs.denote s.N = s.group B) :
    s.code gs G = s.code hs H ∧ (s.stabilizer gs G).denote s.N =
      (s.stabilizer hs H).denote s.N := by
  have same := (code_iff hg hh left right).mpr
    ⟨_,e.restriction_mem fg fh,e.restriction_carries hg.valid hh.valid⟩
  exact ⟨same,stabilizer_eq left right same⟩

end Relabels
end Stage
end Placement

#print axioms Placement.Stage.code_iff
#print axioms Placement.Stage.transporter_spec
#print axioms Placement.Stage.stabilizer_spec
#print axioms Placement.Stage.coset_iff
#print axioms Placement.Stage.normalized
#print axioms Placement.Stage.Relabels.invariant
