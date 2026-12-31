import RootedLayers
import EdgeLevels
import LevelOrder

/-! # Computing a representative from an unordered root edge

Sorting the levels identifies the vertex positions used by every
stage. Ties may be ordered differently in the two runs, and either
endpoint of the distinguished edge can occur first.
-/

namespace Placement.Rooted

open GraphIso GraphIso.Graph GraphIso.Sims Equiv

def arrange (N : ℕ) (lev : Array ℕ) (G : GraphData) : GraphData :=
  relabel G (levelSort N lev)

def edgeForm (Δ N : ℕ) (G : GraphData) (a b : ℕ) : GraphData :=
  let lev := levels N G [a,b]
  form N Δ (sortedLevels N lev) 0 1 (arrange N lev G)

variable {Δ N a b a' b' : ℕ} {G H : GraphData} {p : Perm (Fin N)} {lev lev' : Array ℕ}

theorem arrange_layered (h : LayeredD Δ N G [a,b] lev) (ha : a < N) (hb : b < N)
    (ne : a ≠ b) : LayeredD Δ N (arrange N lev G) [0,1] (sortedLevels N lev) :=
  relabel_layered_of h (levelSort_valid N lev) (fun _ hu => (sorted_get lev hu).symm)
    (sorted_size N lev) (sorted_zero_iff ha hb ne h.levels.zero_iff)

theorem arrange_iso (hg : G.ValidD Δ N) (lev : Array ℕ) :
    IsIso N (arrange N lev G) G ((levelSort N lev).denote N) :=
  fun _ _ hu hv => (relabel_adj hg (levelSort_valid N lev) hu hv).symm

theorem arrange_aligned (hg : G.ValidD Δ N) (hh : H.ValidD Δ N) (iso : IsIso N G H p)
    (related : ∀ v < N, get lev' (act p v) = get lev v) :
    ∃ q, Aligned N (sortedLevels N lev) (arrange N lev G) (arrange N lev' H) q := by
  let l := (levelSort N lev).denote N
  let r := (levelSort N lev').denote N
  have same := sorted_same p related
  refine ⟨r⁻¹ * (p*l),?_,?_⟩
  · intro u hu
    rw [same,act_mul,sorted_get lev' (act_lt _ (act_lt _ hu))]
    change get lev' (act r (act r⁻¹ _)) = _
    rw [act_act_inv,act_mul,related _ (act_lt l hu),← same,sorted_get lev hu]
  · have h := ((arrange_iso hg lev).comp iso).comp (arrange_iso hh lev').inv
    exact fun _ _ hu hv => (h _ _ hu hv).symm

theorem endpoints (hg : G.ValidD Δ N) (e : Adj G a b) :
    a < N ∧ b < N ∧ a ≠ b ∧ 1 < N := by
  have ha := hg.lt_left e
  have hb := hg.lt _ _ e
  have ne : a ≠ b := by rintro rfl; exact hg.irrefl _ e
  exact ⟨ha,hb,ne,by omega⟩

theorem edge_spec (hg : G.ValidD Δ N) (hc : Conn N G) (hd : 2 ≤ Δ) (e : Adj G a b) :
    (edgeForm Δ N G a b).ValidD Δ N ∧ ∃ t, IsIso N G (edgeForm Δ N G a b) t := by
  obtain ⟨ha,hb,ne,hn⟩ := endpoints hg e
  have h := arrange_layered (edge_layered hg hc hd e) ha hb ne
  have done := layers_correct h (by omega) hn (by decide) N
  obtain ⟨t,act⟩ := done.represents
  have iso : IsIso N (edgeForm Δ N G a b) (arrange N (levels N G [a,b]) G) t :=
    fun _ _ hu hv => (act.adj _ _ hu hv).symm
  exact ⟨done.layered.valid,_,(iso.comp (arrange_iso hg _)).inv⟩

theorem edge_same (hg : G.ValidD Δ N) (hh : H.ValidD Δ N)
    (hc : Conn N G) (hc' : Conn N H) (hd : 2 ≤ Δ)
    (e : Adj G a b) (e' : Adj H a' b') (iso : IsIso N G H p)
    (sends : SendsEdge N a b a' b' p) {u v : ℕ} (hu : u < N) (hv : v < N) :
    Adj (edgeForm Δ N G a b) u v ↔ Adj (edgeForm Δ N H a' b') u v := by
  obtain ⟨ha,hb,ne,hn⟩ := endpoints hg e
  obtain ⟨ha',hb',ne',_⟩ := endpoints hh e'
  have left := arrange_layered (edge_layered hg hc hd e) ha hb ne
  have right := arrange_layered (edge_layered hh hc' hd e') ha' hb' ne'
  have related := edge_levels hg hh iso sends
  obtain ⟨q,aligned⟩ := arrange_aligned hg hh iso related
  unfold edgeForm
  dsimp only
  rw [← sorted_same p related] at right ⊢
  exact form_same left right (by omega) hn (by decide) aligned hu hv

end Placement.Rooted

#print axioms Placement.Rooted.edge_spec
#print axioms Placement.Rooted.edge_same
