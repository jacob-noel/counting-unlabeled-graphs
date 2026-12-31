import SelectionStable
import CallBound

/-! # Canonical placement on a represented invariant window

Sort the initial window and compress the generators once. The
selector does not depend on the order of the window or the choice
of generators. A final call to the string solver gives the entire
coset realizing the selected word.
-/

namespace Placement

open GraphIso GraphIso.Sims GraphIso.Luks Equiv

def ordered (pts : List ℕ) : List ℕ := pts.insertionSort (· ≤ ·)

def selectWindow (n : ℕ) (gs : GensData) (pts : List ℕ) (x : StrData) : Result :=
  visit n pts.length (generateModel n gs) (ordered pts) x

variable {n k : ℕ} {gs hs : GensData} {pts qs : List ℕ} {x y : StrData} {g : Perm (Fin n)}

theorem ordered_set (n : ℕ) (pts : List ℕ) : ptsSet n (ordered pts) = ptsSet n pts := by
  ext i
  exact (List.perm_insertionSort (· ≤ ·) pts).mem_iff

theorem ordered_same (i : Input n gs pts) (j : Input n hs qs) (eq : ptsSet n pts = ptsSet n qs) :
    ordered pts = ordered qs := by
  have perm : pts.Perm qs := by
    apply (List.perm_ext_iff_of_nodup i.valid.nodup j.valid.nodup).mpr
    intro v
    by_cases h : v < n
    · exact Set.ext_iff.mp eq ⟨v,h⟩
    · exact iff_of_false (fun hv => h (i.valid.lt _ hv)) (fun hv => h (j.valid.lt _ hv))
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) _)
    (List.pairwise_insertionSort _ _)
  exact (List.perm_insertionSort _ _).trans (perm.trans (List.perm_insertionSort _ _).symm)

theorem Input.prepare (i : Input n gs pts) : Input n (generateModel n gs) (ordered pts) := by
  have p : (ordered pts).Perm pts := List.perm_insertionSort _ _
  obtain ⟨valid,eq,_⟩ := generateModel_spec i.good
  refine ⟨WinData.valid_ofPoints (p.nodup_iff.mpr i.valid.nodup)
    (fun v hv => i.valid.lt v (p.mem_iff.mp hv)),valid,?_⟩
  rw [eq,ordered_set]
  exact i.inv

private theorem length_ordered (pts : List ℕ) : (ordered pts).length = pts.length :=
  List.length_insertionSort _ _

theorem select_realizes (i : Input n gs pts) (x : StrData) :
    Realized n gs x (selectWindow n gs pts x).word := by
  have h := visit_realizes (length_ordered pts).le x i.prepare
  refine ⟨?_,h.size⟩
  have act := h.acts
  rw [(generateModel_spec i.good).2.1] at act
  exact act

theorem select_stable (i : Input n gs pts) (j : Input n hs qs)
    (eq : gs.denote n = hs.denote n) (same : ptsSet n pts = ptsSet n qs)
    (hg : g ∈ gs.denote n) (xy : Matches (ptsSet n pts) g (x.denote n) (y.denote n)) :
    Set.EqOn ((selectWindow n gs pts x).word.denote n)
      ((selectWindow n hs qs y).word.denote n) (ptsSet n pts) := by
  have order := ordered_same i j same
  have len : pts.length = qs.length := by rw [← length_ordered pts,order,length_ordered]
  have hj := j.prepare
  rw [← order] at hj
  have a := (generateModel_spec i.good).2.1
  have b := (generateModel_spec j.good).2.1
  unfold selectWindow
  rw [← order, ← len, ← ordered_set n pts]
  exact visit_stable (length_ordered pts).le i.prepare hj (a.trans (eq.trans b.symm))
    (g := g) (by rwa [a]) (by rwa [ordered_set])

/-- A complete invariant on the window. Equality of the selected
restrictions is itself sufficient for a match. -/
theorem select_iff (i : Input n gs pts) (j : Input n hs qs)
    (eq : gs.denote n = hs.denote n) (same : ptsSet n pts = ptsSet n qs) :
    Set.EqOn ((selectWindow n gs pts x).word.denote n)
      ((selectWindow n hs qs y).word.denote n) (ptsSet n pts) ↔
      ∃ t ∈ gs.denote n, Matches (ptsSet n pts) t (x.denote n) (y.denote n) := by
  refine ⟨fun he => ?_,fun ⟨_,hg,h⟩ => select_stable i j eq same hg h⟩
  obtain ⟨s,hs,act⟩ := (select_realizes i x).acts
  obtain ⟨t,ht,act'⟩ := (select_realizes j y).acts
  rw [← eq] at ht
  refine ⟨t * s⁻¹,(gs.denote n).mul_mem ht ((gs.denote n).inv_mem hs),?_⟩
  intro v hv
  have h := he (i.inv _ ((gs.denote n).inv_mem hs) v hv)
  simpa only [act,act',perm_apply_inv_self,Perm.mul_apply] using h

/-- The recursion count covers all visits, all branches and every
string-solver request made inside the recursion. -/
theorem select_calls (i : Input n gs pts) (hk : Groups.BoundedSections k (gs.denote n))
    (x : StrData) :
    (selectWindow n gs pts x).calls ≤ luksBound 6 (3*k^3+3*k^2+12*k+1) pts.length := by
  obtain ⟨_,eq,short⟩ := generateModel_spec i.good
  have prim := primBounded_of_boundedSections hk
  rw [← eq] at prim
  have h := visit_calls i.prepare short prim (length_ordered pts).le x
  rwa [length_ordered] at h

private theorem read_coordinates (x : Fin n → ℕ) :
    StrData.denote n (Array.ofFn x) = x := funext (get_ofFn x)

/-- Instantiate the semantic interface with the executable recursion. -/
def canonical (i : Input n gs pts) : Canonical (gs.denote n) (ptsSet n pts) ℕ where
  pick x := (selectWindow n gs pts (Array.ofFn x)).word.denote n
  realized x := by
    obtain ⟨t,ht,act⟩ := (select_realizes i (Array.ofFn x)).acts
    rw [read_coordinates] at act
    exact ⟨t,ht,fun v _ => act v⟩
  stable := by
    intro x y g hg xy
    exact select_stable i i rfl rfl hg (by rwa [read_coordinates,read_coordinates])

/-- The two inputs to the string solver now come from a single word. -/
def label (n : ℕ) (gs : GensData) (pts : List ℕ) (x : StrData) : PermData × GensData :=
  transport n gs pts (selectWindow n gs pts x).word x

theorem label_spec (i : Input n gs pts) (x : StrData) :
    Moved i x (selectWindow n gs pts x).word (label n gs pts x) :=
  (select_realizes i x).move i

/-- The represented output generates precisely the permutations of
the input group that realize the chosen word on the given window. -/
theorem label_coset (i : Input n gs pts) (x : StrData) :
    let (t,H) := label n gs pts x
    ∀ g : Perm (Fin n), (t.denote n)⁻¹ * g ∈ H.denote n ↔
      g ∈ gs.denote n ∧ Matches (ptsSet n pts) g
        ((selectWindow n gs pts x).word.denote n) (x.denote n) := by
  have h := label_spec i x
  generalize label n gs pts x = a at h ⊢
  obtain ⟨t,H⟩ := a
  dsimp only at h ⊢
  intro g
  have ha := h.group
  have hm := h.mem
  have hm' := h.agrees
  dsimp only at ha hm hm'
  rw [ha,mem_aut]
  constructor
  · rintro ⟨hg,fixes⟩
    have mem := (gs.denote n).mul_mem hm hg
    rw [mul_inv_cancel_left] at mem
    refine ⟨mem,fun v hv => ?_⟩
    simpa using (fixes v hv).trans (hm' _ (i.inv _ hg v hv))
  · rintro ⟨hg,act⟩
    have mem := (gs.denote n).mul_mem ((gs.denote n).inv_mem hm) hg
    refine ⟨mem,fun v hv => ?_⟩
    rw [hm' _ (i.inv _ mem v hv)]
    simpa using act v hv

end Placement

#print axioms Placement.select_iff
#print axioms Placement.select_calls
#print axioms Placement.canonical
#print axioms Placement.label_coset
