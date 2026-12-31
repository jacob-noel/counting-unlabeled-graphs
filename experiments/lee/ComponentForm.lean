import GraphIso.Graph.Components
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Lex

/-! # Canonical forms by connected components

Apply the connected procedure once per component, sort the resulting
adjacency lists lexicographically, then concatenate them with shifted
vertex numbers. Repeated components retain their full multiplicity.

Two arguments are separate. Lee's balance theorem gives the same sorted
list on isomorphic inputs. For soundness, each canonical component comes
with some ordering of its original vertices. Concatenating those orders
witnesses that the output is a relabeling of the whole input.
-/

namespace Placement

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

/-- Interface required of the connected-graph procedure. -/
structure ConnectedCanonical (Δ : ℕ) (f : ℕ → GraphData → GraphData) : Prop where
  sound : ∀ {N : ℕ} {G : GraphData}, G.ValidD Δ N → Conn N G →
    (f N G).ValidD Δ N ∧ GIso G (f N G)
  invariant : ∀ {N : ℕ} {G H : GraphData} {p : Perm (Fin N)},
    G.ValidD Δ N → H.ValidD Δ N → Conn N G → Conn N H → IsIso N G H p →
    f N G = f N H

namespace Components

def form (f : ℕ → GraphData → GraphData) (G : GraphData) (cs : List ℕ) : GraphData :=
  f cs.length (subG G cs)

def sorted (xs : List GraphData) : List GraphData :=
  ((xs.map Array.toList).insertionSort (· ≤ ·)).map List.toArray

def assemble (xs : List GraphData) : GraphData :=
  xs.foldr (fun X Y => GraphData.union X.size X Y) #[]

variable {Δ N : ℕ} {G H : GraphData} {f : ℕ → GraphData → GraphData}

theorem sorted_perm (xs : List GraphData) : (sorted xs).Perm xs := by
  have p := (List.perm_insertionSort (· ≤ ·) (xs.map Array.toList)).map List.toArray
  simpa [sorted,List.map_map,Function.comp_def] using p

theorem sorted_eq {xs ys : List GraphData} (p : xs.Perm ys) : sorted xs = sorted ys := by
  have q := p.map Array.toList
  unfold sorted
  apply congrArg (List.map List.toArray)
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_insertionSort _ _) ?_
  exact (List.perm_insertionSort _ _).trans (q.trans (List.perm_insertionSort _ _).symm)

theorem sub_valid (hg : G.ValidD Δ N) {cs : List ℕ} (hc : cs ∈ comps N G) :
    (subG G cs).ValidD Δ cs.length :=
  valid_subG (closed_of_mem_comps hg hc) (nodup_of_mem_comps hc) hg

private theorem form_eq (hf : ConnectedCanonical Δ f) (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    {cs ds : List ℕ} (hc : cs ∈ comps N G) (hd : ds ∈ comps N H)
    (iso : GIso (subG G cs) (subG H ds)) : form f G cs = form f H ds := by
  have vg := sub_valid hg hc
  have vh := sub_valid hh hd
  have cg := conn_subG hg hc
  have ch := conn_subG hh hd
  obtain ⟨k,hk,hk',p,e⟩ := iso
  rw [size_subG] at hk hk'
  unfold form
  rw [hk] at vg cg ⊢
  rw [hk'] at vh ch ⊢
  exact hf.invariant vg vh cg ch e

/-- Match and remove one component at a time using the balance theorem.
No decision procedure for isomorphism is used by the program. -/
theorem forms_perm (hf : ConnectedCanonical Δ f) (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    {xs ys : List (List ℕ)} (sx : xs ⊆ comps N G) (sy : ys ⊆ comps N H)
    (bal : Balanced G H xs ys) :
    (xs.map (form f G)).Perm (ys.map (form f H)) := by
  induction xs generalizing ys with
  | nil => rw [bal.eq_nil]; exact .refl _
  | cons c xs ih =>
    obtain ⟨d,hd,iso⟩ := bal.exists
    have p := (List.perm_cons_erase hd).symm
    have same := form_eq hf hg hh (sx List.mem_cons_self) (sy hd) iso
    have tail := ih (fun _ h => sx (List.mem_cons_of_mem _ h))
      (List.erase_subset.trans sy) (bal.step p iso)
    rw [List.map_cons,same]
    exact (tail.cons _).trans (p.map _)

end Components

def componentForm (f : ℕ → GraphData → GraphData) (N : ℕ) (G : GraphData) : GraphData :=
  Components.assemble (Components.sorted ((comps N G).map (Components.form f G)))

variable {Δ N : ℕ} {G H : GraphData} {f : ℕ → GraphData → GraphData}

theorem componentForm_invariant (hf : ConnectedCanonical Δ f)
    (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) {p : Perm (Fin N)} (iso : IsIso N G H p) :
    componentForm f N G = componentForm f N H := by
  unfold componentForm
  exact congrArg Components.assemble (Components.sorted_eq
    (Components.forms_perm hf hg hh (fun _ h => h) (fun _ h => h)
      (balanced_comps hg hh iso)))

namespace Components

/-- Lee's disjoint union, allowing the summands to have different sizes. -/
theorem union_valid {M : ℕ} (hg : G.ValidD Δ N) (hh : H.ValidD Δ M) :
    (GraphData.union N G H).ValidD Δ (N+M) := by
  refine ⟨by rw [size_union,hg.size,hh.size],?_,?_,?_,?_,?_⟩
  · intro u v h
    rcases (adj_union_iff hg).mp h with ⟨_,hv,_⟩ | ⟨_,_,e⟩
    · omega
    · have := hh.lt _ _ e
      omega
  · intro u
    rcases Nat.lt_or_ge u N with lo|hi
    · rw [nbrs_union_lt hg.size lo]
      exact hg.nodup u
    · rw [nbrs_union_ge hg.size hi]
      exact (hh.nodup _).map (fun _ _ e => Nat.add_right_cancel e)
  · intro u v h
    apply (adj_union_iff hg).mpr
    rcases (adj_union_iff hg).mp h with ⟨a,b,e⟩ | ⟨a,b,e⟩
    · exact Or.inl ⟨b,a,hg.symm _ _ e⟩
    · exact Or.inr ⟨b,a,hh.symm _ _ e⟩
  · intro u h
    rcases (adj_union_iff hg).mp h with ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact hg.irrefl _ e
    · exact hh.irrefl _ e
  · intro u
    rcases Nat.lt_or_ge u N with lo|hi
    · rw [nbrs_union_lt hg.size lo]
      exact hg.deg _
    · rw [nbrs_union_ge hg.size hi,List.length_map]
      exact hh.deg _

/-- Reading G on the ordered vertex list xs gives the adjacency relation
of X. Neither the order of neighbors nor equality of arrays is needed. -/
private structure Copy (Δ : ℕ) (G X : GraphData) (xs : List ℕ) : Prop where
  valid : X.ValidD Δ xs.length
  adj : ∀ i j, i < xs.length → j < xs.length →
    (Adj X i j ↔ Adj G (xs.getD i 0) (xs.getD j 0))

private theorem copy_component (hf : ConnectedCanonical Δ f) (hg : G.ValidD Δ N)
    {cs : List ℕ} (hc : cs ∈ comps N G) :
    ∃ xs, xs.Perm cs ∧ Copy Δ G (form f G cs) xs := by
  obtain ⟨valid,iso⟩ := hf.sound (sub_valid hg hc) (conn_subG hg hc)
  obtain ⟨n,_,size,p,hp⟩ := iso.symm
  rw [size_subG] at size
  subst size
  let xs := List.ofFn (cs.get ∘ p)
  have perm : xs.Perm cs := by
    simpa only [List.ofFn_get] using p.ofFn_comp_perm cs.get
  have read (i) (hi : i < cs.length) :
      xs.getD i 0 = cs.getD (act p i) 0 := by
    have lt : i < xs.length := perm.length_eq.symm ▸ hi
    rw [List.getD_eq_getElem _ _ lt,List.getD_eq_getElem _ _ (act_lt p hi)]
    simp [xs,act_of_lt p hi]
  refine ⟨xs,perm,⟨by rw [perm.length_eq]; exact valid,?_⟩⟩
  intro i j hi hj
  rw [perm.length_eq] at hi hj
  rw [read i hi,read j hj,form,← hp i j hi hj,
    adj_subG (closed_of_mem_comps hg hc) (nodup_of_mem_comps hc)]
  simp only [act_lt p hi,act_lt p hj,true_and]

private theorem get_left {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getElem_append_left hi,List.getD_eq_getElem _ _ hi]

/-- Concatenation introduces no edges across the cut because the first
block is closed and the lists are disjoint. -/
private theorem Copy.append {X Y : GraphData} {xs ys : List ℕ} (hg : G.ValidD Δ N)
    (a : Copy Δ G X xs) (b : Copy Δ G Y ys) (cl : Closed G xs) (disj : xs.Disjoint ys) :
    Copy Δ G (GraphData.union X.size X Y) (xs ++ ys) := by
  rw [a.valid.size]
  refine ⟨by rw [List.length_append]; exact union_valid a.valid b.valid,?_⟩
  intro i j hi hj
  rw [List.length_append] at hi hj
  rw [adj_union_iff a.valid]
  have apart {i j} (lo : i < xs.length) (hi : j < ys.length) :
      ¬ Adj G (xs.getD i 0) (ys.getD j 0) :=
    fun e => disj (cl _ (getD_mem lo) _ e) (getD_mem hi)
  rcases Nat.lt_or_ge i xs.length with li|ri <;>
    rcases Nat.lt_or_ge j xs.length with lj|rj
  · rw [get_left li,get_left lj,a.adj i j li lj]
    simp [li,lj,Nat.not_le_of_lt li]
  · rw [get_left li,List.getD_append_right _ _ _ _ rj]
    refine iff_of_false ?_ (apart li (show j-xs.length < ys.length by omega))
    simp [Nat.not_le_of_lt li,Nat.not_lt_of_ge rj]
  · rw [get_left lj,List.getD_append_right _ _ _ _ ri]
    have no := fun h => apart lj (show i-xs.length < ys.length by omega) (hg.symm _ _ h)
    apply iff_of_false _ no
    simp [Nat.not_lt_of_ge ri,Nat.not_le_of_lt lj]
  · rw [List.getD_append_right _ _ _ _ ri,List.getD_append_right _ _ _ _ rj,
      b.adj _ _ (by omega) (by omega)]
    simp [ri,rj,Nat.not_lt_of_ge ri]

private theorem empty_valid (Δ : ℕ) : GraphData.ValidD Δ 0 #[] := by
  have none (i j : ℕ) : ¬ Adj #[] i j := by simp [Adj,nbrs,Array.getD_eq_getD_getElem?]
  exact ⟨rfl,fun i j h => (none i j h).elim,fun _ => List.nodup_nil,
    fun i j h => (none i j h).elim,fun i => none i i,fun _ => Nat.zero_le _⟩

/-- Assembly works for any ordering of the component copies. At each
step remove one occurrence of the head component, even when several
distinct components have equal canonical data. -/
private theorem assemble_spec (hf : ConnectedCanonical Δ f) (hg : G.ValidD Δ N)
    {xs : List (List ℕ)} {ys : List GraphData}
    (sub : xs ⊆ comps N G) (nd : xs.flatten.Nodup) (p : ys.Perm (xs.map (form f G))) :
    ∃ order, order.Perm xs.flatten ∧ Copy Δ G (assemble ys) order := by
  induction ys generalizing xs with
  | nil =>
    have empty := p.symm.eq_nil
    simp only [List.map_eq_nil_iff] at empty
    subst xs
    exact ⟨[],.refl _,empty_valid Δ,fun i _ hi => (Nat.not_lt_zero i hi).elim⟩
  | cons X ys ih =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    have q := List.perm_cons_erase hc
    have decomp := q.flatten.nodup_iff.mp nd
    rw [List.flatten_cons,List.nodup_append] at decomp
    obtain ⟨a,pa,ca⟩ := copy_component hf hg (sub hc)
    obtain ⟨b,pb,cb⟩ := ih (List.erase_subset.trans sub) decomp.2.1
      (p.trans (q.map _)).cons_inv
    have disjoint : a.Disjoint b := List.disjoint_left.mpr fun _ ha hb =>
      decomp.2.2 _ (pa.mem_iff.mp ha) _ (pb.mem_iff.mp hb) rfl
    have closed : Closed G a := fun _ ha _ edge =>
      pa.mem_iff.mpr (closed_of_mem_comps hg (sub hc) _ (pa.mem_iff.mp ha) _ edge)
    exact ⟨a ++ b,(pa.append pb).trans q.flatten.symm,ca.append hg cb closed disjoint⟩

theorem covers (hg : G.ValidD Δ N) :
    (comps N G).flatten.Perm (List.range N) := by
  apply (List.perm_ext_iff_of_nodup (nodup_flatten_comps hg) List.nodup_range).mpr
  intro v
  rw [List.mem_flatten,List.mem_range]
  exact ⟨fun ⟨_,hc,hv⟩ => lt_of_mem_comps hg hc hv,exists_mem_comps hg⟩

/-- A copy that uses every vertex exactly once is isomorphic to G. -/
private theorem Copy.full {X : GraphData} {xs : List ℕ} (hg : G.ValidD Δ N)
    (h : Copy Δ G X xs) (p : xs.Perm (List.range N)) : X.ValidD Δ N ∧ GIso G X := by
  have len := p.length_eq.trans List.length_range
  have nd := p.nodup_iff.mpr List.nodup_range
  have lt (i) (hi : i < N) : i < xs.length := by rwa [len]
  have mem (v) (hv : v < N) := p.mem_iff.mpr (List.mem_range.mpr hv)
  let σ : Perm (Fin N) :=
    { toFun := fun i => ⟨xs.getD i 0,List.mem_range.mp (p.mem_iff.mp (getD_mem (lt _ i.isLt)))⟩
      invFun := fun v => ⟨xs.idxOf v.val,(List.idxOf_lt_length_of_mem (mem _ v.isLt)).trans_eq len⟩
      left_inv := fun i => Fin.ext (idxOf_getD nd (lt _ i.isLt))
      right_inv := fun v => Fin.ext (getD_idxOf (mem _ v.isLt)) }
  have iso : IsIso N X G σ := by
    intro i j hi hj
    rw [act_of_lt _ hi,act_of_lt _ hj]
    exact (h.adj _ _ (lt _ hi) (lt _ hj)).symm
  have valid := h.valid
  rw [len] at valid
  exact ⟨valid,N,hg.size,valid.size,σ⁻¹,iso.inv⟩

end Components

open Components in
theorem componentForm_sound (hf : ConnectedCanonical Δ f) (hg : G.ValidD Δ N) :
    (componentForm f N G).ValidD Δ N ∧ GIso G (componentForm f N G) := by
  obtain ⟨_,p,copy⟩ := assemble_spec hf hg (fun _ h => h) (nodup_flatten_comps hg)
    (sorted_perm _)
  exact copy.full hg (p.trans (covers hg))

end Placement

#print axioms Placement.componentForm_sound
#print axioms Placement.componentForm_invariant
